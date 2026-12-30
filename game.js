/* Прототип «Корсары Сумерек»: локальный игровой цикл.
 * Чистая логика отделена от отрисовки, чтобы её можно было проверять
 * автотестами и переиспользовать в будущих версиях.
 */

'use strict';

const BOARD_SIZE = 11;
const TOKENS_PER_PLAYER = 3;
const LAND_CELL_COUNT = 117;
const FRAME_SIDES = {
  north: { positions: Array.from({ length: BOARD_SIZE }, (_, x) => ({ x, y: -1 })), axis: 'x', sign: 1 },
  south: { positions: Array.from({ length: BOARD_SIZE }, (_, x) => ({ x, y: BOARD_SIZE })), axis: 'x', sign: -1 },
  west: { positions: Array.from({ length: BOARD_SIZE }, (_, y) => ({ x: -1, y })), axis: 'y', sign: 1 },
  east: { positions: Array.from({ length: BOARD_SIZE }, (_, y) => ({ x: BOARD_SIZE, y })), axis: 'y', sign: -1 },
};
const CLOCKWISE_SIDES = ['north', 'east', 'south', 'west'];
const PLAYER_SIDES_BY_COUNT = {
  1: ['north'],
  2: ['north', 'south'],
  3: ['north', 'south', 'west'],
  4: ['north', 'south', 'west', 'east'],
};
const PLAYER_START_SIDES = PLAYER_SIDES_BY_COUNT[2];
const SAVE_VERSION = 6;
const SAVE_STORAGE_KEY = 'corsairs-save-v6';
const SETTINGS_STORAGE_KEY = 'corsairs-settings-v1';
const DEFAULT_SETTINGS = Object.freeze({
  devReveal: false,
  devFreeMove: false,
  hintsEnabled: true,
});
const LEGACY_SAVE_STORAGE_KEYS = [
  'corsairs-save-v1',
  'corsairs-save-v2',
  'corsairs-save-v3',
  'corsairs-save-v4',
  'corsairs-save-v5',
];
const ROTATABLE_ARROW_TYPES = new Set([
  'arrow-1s',
  'arrow-1d',
  'arrow-2s',
  'arrow-2d',
  'arrow-3',
  'gun',
]);
/* Пауза перед перемещением токена эффектом клетки: игрок успевает увидеть,
 * с какой клетки уходит фишка. Сама логика перемещений остаётся синхронной,
 * а промежуточные кадры UI проигрывает с этой задержкой. */
const CELL_EFFECT_MOVE_DELAY_MS = 500;
/* Превью-кадры перемещений: ключ — итоговое состояние хода, значение — снимки
 * клеток, которые токен покидает по пути. В состояние и сохранение не попадают. */
const movePreviews = new WeakMap();
/* Очередь подсказок: ключ — итоговое состояние хода, значение — клетки,
 * открытые за этот ход в порядке входа. В состояние и сохранение не попадает. */
const hintQueues = new WeakMap();

/* Снимок для паузы: та же партия, но без выделения, выбора и уведомления. */
function normalizePreviewState(state) {
  return {
    ...state,
    pendingChoice: null,
    selectedTokenId: null,
    selectedShipId: null,
    notice: null,
  };
}
/* Пауза, в течение которой уведомление о значимом событии нельзя закрыть:
 * защищает от случайного клика по фону или двойного клика сразу после появления. */
const NOTICE_DISMISS_GUARD_MS = 700;

/* Остров оригинала: квадрат 11×11 без углов. */
function isCornerCell(x, y) {
  const last = BOARD_SIZE - 1;
  return (x === 0 && y === 0)
    || (x === last && y === 0)
    || (x === 0 && y === last)
    || (x === last && y === last);
}

/* Водное кольцо вокруг острова: по 11 клеток на сторону, 44 всего.
 * Углы рамки не являются игровыми клетками: на повороте соседние стороны
 * соединяются диагональной связью между крайними боковыми клетками.
 * Порядок массива совпадает с обходом по часовой стрелке. */
const WATER_CELLS = [
  ...Array.from({ length: BOARD_SIZE }, (_, x) => ({ x, y: -1 })),
  ...Array.from({ length: BOARD_SIZE }, (_, y) => ({ x: BOARD_SIZE, y })),
  ...Array.from({ length: BOARD_SIZE }, (_, index) => ({ x: BOARD_SIZE - 1 - index, y: BOARD_SIZE })),
  ...Array.from({ length: BOARD_SIZE }, (_, index) => ({ x: -1, y: BOARD_SIZE - 1 - index })),
];

function isWaterCell(x, y) {
  if (!Number.isInteger(x) || !Number.isInteger(y)) return false;
  if (x < -1 || x > BOARD_SIZE || y < -1 || y > BOARD_SIZE) return false;
  const onVerticalSide = x === -1 || x === BOARD_SIZE;
  const onHorizontalSide = y === -1 || y === BOARD_SIZE;
  return (onVerticalSide || onHorizontalSide) && !(onVerticalSide && onHorizontalSide);
}

function waterNeighbors(x, y) {
  const index = WATER_CELLS.findIndex((cell) => cell.x === x && cell.y === y);
  if (index === -1) return [];
  const previous = WATER_CELLS[(index + WATER_CELLS.length - 1) % WATER_CELLS.length];
  const next = WATER_CELLS[(index + 1) % WATER_CELLS.length];
  return [{ ...previous }, { ...next }];
}

/* Стрелка или лёд, ведущие в срезанный угол острова, выводят пирата в воду
 * на ближайшую боковую водную клетку, а не на несуществующую угловую. */
function cornerExitWaterCell(cell, tx, ty, dx, dy) {
  if (!isCornerCell(tx, ty)) return { x: tx, y: ty };
  if (dx !== 0 && dy !== 0) {
    return { x: cell.x, y: ty === 0 ? -1 : BOARD_SIZE };
  }
  if (dx !== 0) {
    return { x: tx === 0 ? -1 : BOARD_SIZE, y: cell.y };
  }
  return { x: cell.x, y: ty === 0 ? -1 : BOARD_SIZE };
}

function isValidStuckState(stuck) {
  if (stuck === null) return true;
  if (!stuck || typeof stuck !== 'object' || Array.isArray(stuck)) return false;
  if (stuck.type === 'pitfall') return true;
  if (stuck.type === 'rotate') return Number.isInteger(stuck.step) && stuck.step >= 1;
  return false;
}

/* Пока в прототипе одна команда на игрока; союзы 2×2 появятся позже. */
function areAlliedOwners(ownerA, ownerB) {
  return ownerA === ownerB;
}

/* Единый набор полей для погибшего токена: сохранение требует, чтобы
 * мёртвый токен не оставался в воде и не имел статуса stuck. */
function deadTokenFields() {
  return {
    dead: true,
    x: null,
    y: null,
    onShipId: null,
    cargo: null,
    inWater: false,
    stuck: null,
    skipTurn: false,
    mustSwear: false,
    inCave: false,
    converted: false,
  };
}

const PLAYERS = [
  { id: 0, name: 'Корсар Эбен', color: 'red' },
  { id: 1, name: 'Корсар Скар', color: 'blue' },
  { id: 2, name: 'Корсар Оникс', color: 'green' },
  { id: 3, name: 'Корсар Янтарь', color: 'yellow' },
];

/* Имена персонажей — данные, а не разметка: таблица по команде и номеру. */
const CHARACTER_NAMES = {
  0: ['Барт Трёхпалый', 'Джек Лунатик', 'Мэри Рассвет'],
  1: ['Оливье Туман', 'Том Дубина', 'Анн Гроза'],
  2: ['Гарри Волна', 'Лиззи Вьюга', 'Сэм Кремень'],
  3: ['Марко Ветер', 'Роза Тень', 'Финн Уголёк'],
};

/* Персонажи острова: id совпадает с типом клетки, а isPirate определяет
 * возможность управлять кораблём. */
const ISLAND_CHARACTERS = {
  robinson: {
    id: 'robinson',
    name: 'Робинзон',
    isPirate: true,
    portrait: 'assets/portraits/characters/robinson.png',
  },
  padre: {
    id: 'padre',
    name: 'Падре',
    isPirate: false,
    portrait: 'assets/portraits/characters/padre.png',
  },
  tuzemets: {
    id: 'tuzemets',
    name: 'Туземец',
    isPirate: false,
    portrait: 'assets/portraits/characters/tuzemets.png',
  },
};

/* Базовые направления стрелок при rotation = 0. */
const ARROW_BASE_DIRECTIONS = {
  'arrow-1s': [[0, -1]],
  'arrow-1d': [[1, -1]],
  'arrow-2s': [[0, -1], [1, 0]],
  'arrow-2d': [[1, -1], [1, 1]],
  'arrow-3': [[0, -1], [1, 0], [0, 1]],
  'arrow-4s': [[0, -1], [1, 0], [0, 1], [-1, 0]],
  'arrow-4d': [[1, -1], [1, 1], [-1, 1], [-1, -1]],
  gun: [[1, 0]],
};

function rotateVector(dx, dy, rotation) {
  let x = dx;
  let y = dy;
  for (let i = 0; i < (rotation || 0) % 4; i += 1) {
    [x, y] = [-y, x];
  }
  return { dx: x, dy: y };
}

function arrowDirections(cell) {
  if (!cell || !ARROW_BASE_DIRECTIONS[cell.typeId]) return [];
  const rotation = Number.isInteger(cell.rotation) ? cell.rotation : 0;
  return ARROW_BASE_DIRECTIONS[cell.typeId].map(([dx, dy]) => rotateVector(dx, dy, rotation));
}

/* Пушка тоже хранит направление в ARROW_BASE_DIRECTIONS, но стрелкой не является:
 * у неё собственный эффект выброса по линии ствола. */
function isArrowType(typeId) {
  return Boolean(ARROW_BASE_DIRECTIONS[typeId]) && typeId !== 'gun';
}

function isUntouchedPadre(token) {
  return Boolean(token && !token.dead && token.kind === 'character'
    && token.characterId === 'padre' && !token.converted);
}

function isTuzemets(token) {
  return Boolean(token && !token.dead && token.kind === 'character' && token.characterId === 'tuzemets');
}

/* Следующий свободный номер фишки в команде: стартовые пираты занимают
 * номера 1..TOKENS_PER_PLAYER, присоединённые персонажи — следующие. */
function nextCrewNumber(tokens, ownerId) {
  const used = new Set(
    (Array.isArray(tokens) ? tokens : [])
      .filter((token) => token && token.ownerId === ownerId && Number.isInteger(token.num))
      .map((token) => token.num),
  );
  let num = TOKENS_PER_PLAYER + 1;
  while (used.has(num)) num += 1;
  return num;
}

function tokenCargoArray(token) {
  return token && Array.isArray(token.cargo) ? token.cargo : [];
}

function hasCargo(token) {
  return tokenCargoArray(token).length > 0;
}

function cargoCoins(cargo) {
  return Array.isArray(cargo) ? cargo.filter((item) => item === 'coin').length : 0;
}

function cargoCrowns(cargo) {
  return Array.isArray(cargo) ? cargo.filter((item) => item === 'crown').length : 0;
}

function tokenCargoValue(token) {
  if (!token || !Array.isArray(token.cargo)) return 0;
  return token.cargo.reduce((total, item) => {
    if (item === 'coin') return total + 1;
    if (item === 'crown') return total + 3;
    return total;
  }, 0);
}

function tokenPositionKey(token) {
  if (!token || token.dead) return null;
  if (token.onShipId != null) return `ship:${token.onShipId}`;
  if (Number.isInteger(token.x) && Number.isInteger(token.y)) {
    return token.inWater ? `water:${token.x},${token.y}` : `cell:${token.x},${token.y}`;
  }
  return null;
}

/* Статы игрока: на старте оба значения нулевые. */
const STAT_DEFS = [
  { key: 'gold', label: 'Золото', icon: 'assets/icons/gold.png' },
  { key: 'rum', label: 'Ром', icon: 'assets/icons/rum.png' },
];

/* Каталог клеток острова: 44 вида, 117 клеток в колоде.
 * id — логический идентификатор типа, art — имя файла лица: assets/cells/<art>.png.
 * Названия временные и придуманы заново по naming-policy.
 * symbol и tone — заглушка лица, пока картинка не сгенерирована. */
const CELL_TYPES = [
  // Пустые клетки — 18 шт., 4 вида.
  { id: 'empty-1', art: 'empty', name: 'Пустой берег', description: 'Ничего не происходит. Ход можно закончить здесь.', count: 5, symbol: '·', tone: 'leaf' },
  { id: 'empty-2', art: 'empty', name: 'Пустой берег', description: 'Ничего не происходит. Ход можно закончить здесь.', count: 5, symbol: '·', tone: 'leaf' },
  { id: 'empty-3', art: 'empty', name: 'Пустой берег', description: 'Ничего не происходит. Ход можно закончить здесь.', count: 4, symbol: '·', tone: 'leaf' },
  { id: 'empty-4', art: 'empty', name: 'Пустой берег', description: 'Ничего не происходит. Ход можно закончить здесь.', count: 4, symbol: '·', tone: 'leaf' },
  // Указатели — 21 шт., 7 видов.
  { id: 'arrow-1s', art: 'arrow-1s', name: 'Указатель: один путь', description: 'Сразу иди в указанном направлении.', count: 3, symbol: '↑', tone: 'sand' },
  { id: 'arrow-1d', art: 'arrow-1d', name: 'Указатель: один путь по диагонали', description: 'Сразу иди в указанном направлении.', count: 3, symbol: '↗', tone: 'sand' },
  { id: 'arrow-2s', art: 'arrow-2s', name: 'Указатель: два пути', description: 'Выбери одно из двух направлений и сразу иди туда.', count: 3, symbol: '↑→', tone: 'sand' },
  { id: 'arrow-2d', art: 'arrow-2d', name: 'Указатель: два пути по диагонали', description: 'Выбери одно из двух направлений и сразу иди туда.', count: 3, symbol: '↗↘', tone: 'sand' },
  { id: 'arrow-3', art: 'arrow-3', name: 'Указатель: три пути', description: 'Выбери одно из трёх направлений и сразу иди туда.', count: 3, symbol: '↑→↓', tone: 'sand' },
  { id: 'arrow-4s', art: 'arrow-4s', name: 'Указатель: четыре пути', description: 'Выбери любое из четырёх направлений и сразу иди туда.', count: 3, symbol: '↑→↓←', tone: 'sand' },
  { id: 'arrow-4d', art: 'arrow-4d', name: 'Указатель: четыре пути по диагонали', description: 'Выбери любое из четырёх направлений и сразу иди туда.', count: 3, symbol: '↖↗↘↙', tone: 'sand' },
  { id: 'horse', art: 'horse', name: 'Скакун', description: 'Ход конём: две клетки по одной оси и одна по другой. Открывается только клетка приземления.', count: 2, symbol: '♞', tone: 'sand' },
  // Клетки-ступени — 12 шт., 4 вида.
  { id: 'rotate-2', art: 'rotate', name: 'Чащоба', description: 'Проходится за два хода по ступеням: встань на первую и продолжай в следующие ходы.', count: 5, symbol: '2', tone: 'leaf' },
  { id: 'rotate-3', art: 'rotate', name: 'Зыбучие пески', description: 'Проходится за три хода по ступеням: встань на первую и продолжай в следующие ходы.', count: 4, symbol: '3', tone: 'sand' },
  { id: 'rotate-4', art: 'rotate', name: 'Гиблая топь', description: 'Проходится за четыре хода по ступеням: встань на первую и продолжай в следующие ходы.', count: 2, symbol: '4', tone: 'dark' },
  { id: 'rotate-5', art: 'rotate', name: 'Скалистые кручи', description: 'Проходится за пять ходов по ступеням: встань на первую и продолжай в следующие ходы.', count: 1, symbol: '5', tone: 'stone' },
  { id: 'ice', art: 'ice', name: 'Льдина', description: 'Повтори движение, которым попал на клетку.', count: 6, symbol: '❄', tone: 'water' },
  { id: 'pitfall', art: 'pitfall', name: 'Западня', description: 'Стой, пока на клетку не придёт свой или союзный пират.', count: 3, symbol: '⚙', tone: 'danger' },
  { id: 'crocodile', art: 'crocodile', name: 'Зубастая пасть', description: 'Вернись на клетку, с которой пришёл.', count: 4, symbol: '🐊', tone: 'danger' },
  { id: 'cannibal', art: 'cannibal', name: 'Засада дикарей', description: 'Пират, вошедший на клетку, погибает вместе с грузом.', count: 1, symbol: '💀', tone: 'danger' },
  { id: 'fort', art: 'fort', name: 'Сторожевая башня', description: 'Защищает от удара. С золотом входить нельзя.', count: 2, symbol: '🏰', tone: 'stone' },
  { id: 'fort-aborigine', art: 'fort-aborigine', name: 'Башня с шаманкой', description: 'Защищает от удара и позволяет воскрешать погибших пиратов. С золотом входить нельзя.', count: 1, symbol: '👸', tone: 'stone' },
  { id: 'chest-1', art: 'chest', name: 'Клад: 1 монета', description: 'Положи на клетку одну монету — её можно унести на корабль.', count: 5, symbol: '1', tone: 'gold' },
  { id: 'chest-2', art: 'chest', name: 'Клад: 2 монеты', description: 'Положи на клетку две монеты — их можно унести на корабль.', count: 5, symbol: '2', tone: 'gold' },
  { id: 'chest-3', art: 'chest', name: 'Клад: 3 монеты', description: 'Положи на клетку три монеты — их можно унести на корабль.', count: 3, symbol: '3', tone: 'gold' },
  { id: 'chest-4', art: 'chest', name: 'Клад: 4 монеты', description: 'Положи на клетку четыре монеты — их можно унести на корабль.', count: 2, symbol: '4', tone: 'gold' },
  { id: 'chest-5', art: 'chest', name: 'Клад: 5 монет', description: 'Положи на клетку пять монет — их можно унести на корабль.', count: 1, symbol: '5', tone: 'gold' },
  { id: 'treasure', art: 'treasure', name: 'Корона галеона', description: 'Переносится как одна монета, но на корабле считается за три.', count: 1, symbol: '👑', tone: 'gold' },
  { id: 'airplane', art: 'airplane', name: 'Биплан', description: 'Один раз за игру переносит пирата с поклажей на любую клетку острова.', count: 1, symbol: '✈', tone: 'water' },
  { id: 'caramba', art: 'caramba', name: 'Проклятие', description: 'Пират обязан выругаться, иначе пропадает.', count: 1, symbol: '❗', tone: 'danger' },
  { id: 'balloon', art: 'balloon', name: 'Аэростат', description: 'Сразу возвращает пирата с поклажей на его корабль.', count: 2, symbol: '🎈', tone: 'water' },
  { id: 'gun', art: 'gun', name: 'Единорог', description: 'Выбрасывает пирата вместе с грузом по направлению ствола.', count: 2, symbol: '💣', tone: 'danger' },
  { id: 'lighthouse', art: 'lighthouse', name: 'Путеводный огонь', description: 'Один раз за игру позволяет посмотреть четыре закрытые клетки.', count: 1, symbol: '🗼', tone: 'stone' },
  { id: 'robinson', art: 'robinson', name: 'Робинзон', description: 'Выброшенный на остров моряк. Сохранил саблю и порох — присоединяется к нашедшему как ещё один пират.', count: 1, symbol: '👴', tone: 'leaf' },
  { id: 'padre', art: 'padre', name: 'Падре', description: 'Священник-отшельник. Оружия не берёт и золота не носит — только проповедует.', count: 1, symbol: '✝', tone: 'stone' },
  { id: 'tuzemets', art: 'tuzemets', name: 'Туземец', description: 'Молодой островитянин, знающий здесь каждую тропу. Привык таскать тяжести: носит две монеты, но не дерётся — он не пират.', count: 1, symbol: '👦', tone: 'leaf' },
  { id: 'bottles-1', art: 'bottles', name: 'Ромовый запас: 1 бутылка', description: 'Бутылки сразу появляются на корабле. Ром помогает выйти из ямы или лабиринта.', count: 3, symbol: '🍾1', tone: 'gold' },
  { id: 'bottles-2', art: 'bottles', name: 'Ромовый запас: 2 бутылки', description: 'Бутылки сразу появляются на корабле. Ром помогает выйти из ямы или лабиринта.', count: 2, symbol: '🍾2', tone: 'gold' },
  { id: 'bottles-3', art: 'bottles', name: 'Ромовый запас: 3 бутылки', description: 'Бутылки сразу появляются на корабле. Ром помогает выйти из ямы или лабиринта.', count: 1, symbol: '🍾3', tone: 'gold' },
  { id: 'keg', art: 'keg', name: 'Ромовая бочка', description: 'Пират пропускает один ход.', count: 4, symbol: '🛢', tone: 'gold' },
  { id: 'cave', art: 'cave', name: 'Подземный лаз', description: 'Вход в подземный ход. Когда найдены два входа, пираты переходят между ними за один ход.', count: 4, symbol: '🕳', tone: 'dark' },
  { id: 'earthquake', art: 'earthquake', name: 'Разлом', description: 'Поменяй местами две клетки, на которых никого и ничего нет.', count: 1, symbol: '💥', tone: 'danger' },
  { id: 'jungle', art: 'jungle', name: 'Непролазные дебри', description: 'Нельзя драться и заходить с предметами.', count: 3, symbol: '🌴', tone: 'leaf' },
  { id: 'grove', art: 'grove', name: 'Пылающая роща', description: 'Один ход каждый игрок ходит пиратами соседа.', count: 2, symbol: '🔥', tone: 'danger' },
];

/* В локальных партиях «Пылающая роща» временно отключена: её слоты
 * заменяются обычными пустыми клетками. Запись каталога и арт остаются
 * для будущего сетевого режима. */
const LOCAL_CELL_REPLACEMENTS = Object.freeze({ grove: 'empty-1' });

/* ===== Чистая логика игры ===== */

const GameLogic = {
  BOARD_SIZE,
  TOKENS_PER_PLAYER,
  LAND_CELL_COUNT,
  WATER_CELLS,
  FRAME_SIDES,
  PLAYER_START_SIDES,
  PLAYER_SIDES_BY_COUNT,
  CLOCKWISE_SIDES,
  SAVE_VERSION,
  SAVE_STORAGE_KEY,
  SETTINGS_STORAGE_KEY,
  DEFAULT_SETTINGS,
  LEGACY_SAVE_STORAGE_KEYS,
  ROTATABLE_ARROW_TYPES,
  PLAYERS,
  CHARACTER_NAMES,
  ISLAND_CHARACTERS,
  STAT_DEFS,
  CELL_TYPES,
  LOCAL_CELL_REPLACEMENTS,
  ARROW_BASE_DIRECTIONS,
  isWaterCell,
  waterNeighbors,
  areAlliedOwners,
  arrowDirections,
  isArrowType,
  CELL_EFFECT_MOVE_DELAY_MS,

  /* Пользовательские настройки: булевы поля читаются по отдельности,
   * повреждённое значение или неверный тип поля дают значение по умолчанию. */
  normalizeSettings(value) {
    const source = value && typeof value === 'object' && !Array.isArray(value) ? value : {};
    const normalized = { ...DEFAULT_SETTINGS };
    for (const key of Object.keys(DEFAULT_SETTINGS)) {
      if (typeof source[key] === 'boolean') normalized[key] = source[key];
    }
    return normalized;
  },

  /* Чтение настроек из хранилища: отсутствие или порча ключа дают значения
   * по умолчанию, а партия продолжает работать. */
  loadSettingsFromStorage(storage) {
    try {
      const raw = storage && typeof storage.getItem === 'function'
        ? storage.getItem(SETTINGS_STORAGE_KEY)
        : null;
      if (!raw) return { ...DEFAULT_SETTINGS };
      return GameLogic.normalizeSettings(JSON.parse(raw));
    } catch (error) {
      return { ...DEFAULT_SETTINGS };
    }
  },

  /* Запись настроек в отдельный ключ, не связанный с сохранением партии. */
  saveSettingsToStorage(storage, settings) {
    const normalized = GameLogic.normalizeSettings(settings);
    try {
      if (storage && typeof storage.setItem === 'function') {
        storage.setItem(SETTINGS_STORAGE_KEY, JSON.stringify(normalized));
      }
    } catch (error) {
      /* Недоступное или переполненное хранилище не должно ломать партию. */
    }
    return normalized;
  },

  /* Очистка сохранения партии не трогает пользовательские настройки. */
  clearPartySaveFromStorage(storage) {
    try {
      if (!storage || typeof storage.removeItem !== 'function') return;
      storage.removeItem(SAVE_STORAGE_KEY);
      for (const legacyKey of LEGACY_SAVE_STORAGE_KEYS) {
        storage.removeItem(legacyKey);
      }
    } catch (error) {
      /* Хранилище недоступно — очищать нечего. */
    }
  },

  /* Подсказка показывается для всех типов, кроме простых клеток. */
  hintEligible(typeId) {
    if (typeof typeId !== 'string') return false;
    if (typeId.startsWith('empty-') || typeId.startsWith('arrow-')) return false;
    if (typeId === 'horse' || typeId === 'ice') return false;
    return Boolean(GameLogic.getCellType(typeId));
  },

  /* Превью-снимок клетки, которую токен покидает из-за эффекта клетки. */
  _recordPreview(state, ctx) {
    if (!ctx || !Array.isArray(ctx.previews)) return;
    ctx.previews.push(normalizePreviewState(state));
  },

  /* Привязывает превью к итоговому состоянию хода; в само состояние они не входят. */
  _registerPreviews(finalState, ctx) {
    if (!ctx || !Array.isArray(ctx.previews) || ctx.previews.length === 0) return finalState;
    movePreviews.set(finalState, ctx.previews);
    return finalState;
  },

  /* Отдаёт и удаляет превью хода: UI проигрывает их перед показом итога. */
  takePreviews(state) {
    if (!state || typeof state !== 'object') return [];
    const previews = movePreviews.get(state);
    if (!previews) return [];
    movePreviews.delete(state);
    return previews;
  },

  /* Привязывает очередь новых подсказок к итоговому состоянию действия.
   * Очередь не попадает в состояние и сохранение; UI забирает её через takeHints. */
  _registerHints(finalState, ctx) {
    if (!finalState || !ctx || !Array.isArray(ctx.openedCells) || ctx.openedCells.length === 0) {
      return finalState;
    }
    const seen = new Set(Array.isArray(finalState.seenHintTypes) ? finalState.seenHintTypes : []);
    const queue = [];
    for (const typeId of ctx.openedCells) {
      if (!GameLogic.hintEligible(typeId)) continue;
      if (seen.has(typeId)) continue;
      seen.add(typeId);
      queue.push(typeId);
    }
    if (queue.length === 0) return finalState;
    hintQueues.set(finalState, queue);
    return finalState;
  },

  /* Отдаёт и удаляет очередь подсказок действия; при выключенных подсказках пусто. */
  takeHints(state, enabled = true) {
    if (!state || typeof state !== 'object') return [];
    const queue = hintQueues.get(state);
    if (!queue) return [];
    hintQueues.delete(state);
    if (!enabled) return [];
    return queue;
  },

  /* Помечает показанные типы увиденными после подтверждения последней подсказки. */
  markHintsSeen(state, typeIds) {
    if (!state || !Array.isArray(typeIds) || typeIds.length === 0) return state;
    const existing = Array.isArray(state.seenHintTypes) ? [...state.seenHintTypes] : [];
    const seen = new Set(existing);
    let changed = false;
    for (const typeId of typeIds) {
      if (!GameLogic.hintEligible(typeId) || seen.has(typeId)) continue;
      seen.add(typeId);
      existing.push(typeId);
      changed = true;
    }
    if (!changed) return state;
    return { ...state, seenHintTypes: existing };
  },

  createInitialState(options = {}) {
    // Прежний вызов createInitialState(rng) продолжает работать.
    const config = typeof options === 'function' ? { rng: options } : (options || {});
    const developerMode = Boolean(config.developerMode);
    const playerCount = config.playerCount || (developerMode ? 1 : 2);
    const rng = config.rng || Math.random;
    const sides = GameLogic.PLAYER_SIDES_BY_COUNT[playerCount];
    if (!sides) throw new Error(`Неподдерживаемое число игроков: ${playerCount}`);
    const players = PLAYERS.slice(0, playerCount).map(({ id, name, color }) => ({ id, name, color }));
    const tokens = [];
    const ships = players.map((player, index) => {
      const side = sides[index];
      const centerIndex = Math.floor(BOARD_SIZE / 2);
      const position = FRAME_SIDES[side].positions[centerIndex];
      return {
        id: index,
        ownerId: player.id,
        side,
        x: position.x,
        y: position.y,
        heading: GameLogic.defaultShipHeading(side),
      };
    });
    for (const player of players) {
      for (let i = 0; i < TOKENS_PER_PLAYER; i += 1) {
        tokens.push({
          id: tokens.length,
          ownerId: player.id,
          kind: 'pirate',
          num: i + 1,
          characterId: null,
          x: null,
          y: null,
          onShipId: player.id,
          cargo: [],
          dead: false,
          inWater: false,
          stuck: null,
          skipTurn: false,
          mustSwear: false,
          inCave: false,
          converted: false,
        });
      }
    }
    const cells = GameLogic.createCellDeck(rng);
    const stats = players.map(() => ({ gold: 0, rum: 0 }));
    return GameLogic.recomputeGoldOnBoard({
      players,
      mode: { playerCount, developerMode },
      ships,
      tokens,
      cells,
      activePlayerIndex: 0,
      selectedTokenId: null,
      selectedShipId: null,
      stats,
      moveNumber: 1,
      lastEvent: 'Партия началась',
      notice: null,
      pendingChoice: null,
      gameOver: false,
      goldOnBoard: 0,
      seenHintTypes: [],
    });
  },

  /* Колода из 117 клеток: количества берутся из каталога, порядок тасуется
   * Фишером—Йетсом и раскладывается по клеткам острова рубашкой вверх. */
  createCellDeck(rng = Math.random) {
    const deck = [];
    for (const type of CELL_TYPES) {
      const localTypeId = LOCAL_CELL_REPLACEMENTS[type.id] || type.id;
      for (let i = 0; i < type.count; i += 1) deck.push(localTypeId);
    }
    for (let i = deck.length - 1; i > 0; i -= 1) {
      const j = Math.floor(rng() * (i + 1));
      [deck[i], deck[j]] = [deck[j], deck[i]];
    }
    const cells = [];
    let index = 0;
    for (let y = 0; y < BOARD_SIZE; y += 1) {
      for (let x = 0; x < BOARD_SIZE; x += 1) {
        if (isCornerCell(x, y)) continue;
        const typeId = deck[index];
        cells.push({
          x,
          y,
          typeId,
          faceUp: false,
          rotation: GameLogic.isRotatableArrow(typeId) ? Math.floor(rng() * 4) % 4 : 0,
          coins: 0,
          crowns: 0,
          lootInitialized: false,
          used: false,
          peeked: false,
        });
        index += 1;
      }
    }
    return cells;
  },

  cellAt(state, x, y) {
    return state.cells.find((cell) => cell.x === x && cell.y === y) || null;
  },

  getCellType(typeId) {
    return CELL_TYPES.find((type) => type.id === typeId) || null;
  },

  isRotatableArrow(typeId) {
    return ROTATABLE_ARROW_TYPES.has(typeId);
  },

  /* На клетках, где пират не может остановиться, нельзя оставлять предметы. */
  isNoStopCellType(typeId) {
    return typeId === 'crocodile'
      || typeId === 'ice'
      || isArrowType(typeId)
      || typeId === 'horse'
      || typeId === 'balloon'
      || typeId === 'gun';
  },

  canLeaveCargoOnCell(cell) {
    return Boolean(cell && cell.faceUp && !GameLogic.isNoStopCellType(cell.typeId));
  },

  cargoValue(cargo) {
    if (Array.isArray(cargo)) {
      return cargo.reduce((total, item) => {
        if (item === 'coin') return total + 1;
        if (item === 'crown') return total + 3;
        return total;
      }, 0);
    }
    if (cargo === 'coin') return 1;
    if (cargo === 'crown') return 3;
    return 0;
  },

  recomputeGoldOnBoard(state) {
    let total = 0;
    for (const cell of state.cells) {
      total += (cell.coins || 0) + ((cell.crowns || 0) * 3);
    }
    for (const token of state.tokens) {
      if (!token.dead) total += GameLogic.cargoValue(token.cargo);
    }
    return { ...state, goldOnBoard: total };
  },

  lootForCellType(typeId) {
    if (typeId === 'treasure') return { coins: 0, crowns: 1 };
    const match = typeof typeId === 'string' ? /^chest-([1-5])$/.exec(typeId) : null;
    return match ? { coins: Number(match[1]), crowns: 0 } : { coins: 0, crowns: 0 };
  },

  rumForCellType(typeId) {
    const match = typeof typeId === 'string' ? /^bottles-([1-3])$/.exec(typeId) : null;
    return match ? Number(match[1]) : 0;
  },

  isDeveloperMode(state) {
    return Boolean(state && state.mode && state.mode.developerMode);
  },

  hasInfiniteRum(state) {
    return GameLogic.isDeveloperMode(state);
  },

  statDisplayValue(state, playerIndex, statKey) {
    if (statKey === 'rum' && GameLogic.hasInfiniteRum(state)) return '∞';
    const playerStats = state && state.stats ? state.stats[playerIndex] : null;
    return playerStats ? String(playerStats[statKey]) : '';
  },

  cellDisplayMode(state, cell, devReveal = false) {
    if (!cell) return 'closed';
    if (cell.faceUp) return 'open';
    if (devReveal && GameLogic.isDeveloperMode(state)) return 'dev-reveal';
    if (cell.peeked) return 'peek';
    return 'closed';
  },

  cellFaceCount(type) {
    const typeId = typeof type === 'string' ? type : (type && (type.id || type.typeId));
    if (typeof typeId !== 'string') return null;
    const bottles = /^bottles-([1-3])$/.exec(typeId);
    if (bottles) return Number(bottles[1]);
    const rotate = /^rotate-([2-5])$/.exec(typeId);
    return rotate ? Number(rotate[1]) : null;
  },

  initializeCellLoot(cell) {
    if (!cell || cell.lootInitialized) return cell;
    const loot = GameLogic.lootForCellType(cell.typeId);
    return {
      ...cell,
      coins: (cell.coins || 0) + loot.coins,
      crowns: (cell.crowns || 0) + loot.crowns,
      lootInitialized: true,
      used: Boolean(cell.used),
    };
  },

  revealCell(cells, x, y) {
    const target = cells.find((cell) => cell.x === x && cell.y === y);
    if (!target || target.faceUp) return cells;
    const opened = { ...GameLogic.initializeCellLoot(target), faceUp: true, peeked: false };
    return cells.map((cell) => (cell === target ? opened : cell));
  },

  /* Открывает клетку. При первом открытии бутылок персонаж-открыватель
   * получает особое правило: Туземец выпивает бутылку и выходит из игры,
   * нетронутый Падре превращается в пирата. */
  openCell(state, x, y, openerOwnerId = null, openerTokenId = null) {
    const target = state.cells.find((cell) => cell.x === x && cell.y === y);
    if (!target || target.faceUp) return state;
    const cells = GameLogic.revealCell(state.cells, x, y);
    const rum = GameLogic.rumForCellType(target.typeId);
    let tokens = state.tokens;
    let stats = state.stats;
    let opener = null;
    if (openerTokenId != null) {
      opener = tokens.find((token) => token.id === openerTokenId && !token.dead) || null;
    } else if (openerOwnerId != null) {
      opener = tokens.find((token) => token.ownerId === openerOwnerId
        && !token.dead && token.x === x && token.y === y) || null;
    } else {
      opener = tokens.find((token) => !token.dead && token.x === x && token.y === y) || null;
    }
    if (rum > 0) {
      let ownerId = openerOwnerId;
      let awarded = rum;
      if (opener && isTuzemets(opener)) {
        ownerId = opener.ownerId;
        awarded = Math.max(0, rum - 1);
        tokens = tokens.map((token) => (
          token.id === opener.id ? { ...token, ...deadTokenFields() } : token
        ));
      } else if (opener && isUntouchedPadre(opener)) {
        ownerId = opener.ownerId;
        awarded = Math.max(0, rum - 1);
        tokens = tokens.map((token) => (
          token.id === opener.id ? { ...token, converted: true, cargo: [] } : token
        ));
      } else if (ownerId == null && opener) {
        ownerId = opener.ownerId;
      }
      if (ownerId != null && state.stats[ownerId] && awarded > 0) {
        stats = stats.map((playerStats, index) => (
          index === ownerId ? { ...playerStats, rum: playerStats.rum + awarded } : playerStats
        ));
      }
    }
    return GameLogic.recomputeGoldOnBoard({ ...state, cells, tokens, stats });
  },

  characterName(ownerId, num) {
    const names = GameLogic.CHARACTER_NAMES[ownerId] || [];
    return names[num - 1] || `Персонаж ${num}`;
  },

  isPirateToken(token) {
    if (!token || token.dead) return false;
    if (token.kind === 'character') {
      if (token.characterId === 'robinson') return true;
      if (token.characterId === 'padre') return Boolean(token.converted);
      return false;
    }
    return token.kind === 'pirate';
  },

  tokenName(token) {
    if (!token) return '';
    if (token.kind === 'character') {
      const character = ISLAND_CHARACTERS[token.characterId];
      return character ? character.name : 'Персонаж';
    }
    return GameLogic.characterName(token.ownerId, token.num);
  },

  /* Подпись токена для интерфейса: превращённый Падре помечается как пират. */
  tokenLabel(token) {
    if (!token) return '';
    const name = GameLogic.tokenName(token);
    if (token.kind === 'character' && token.characterId === 'padre' && token.converted) {
      return `${name} (пират)`;
    }
    return name;
  },

  tokenPortrait(token) {
    if (!token || token.kind !== 'character') return null;
    const character = ISLAND_CHARACTERS[token.characterId];
    return character ? character.portrait : null;
  },

  isCannibalImmune(token) {
    return Boolean(token && token.kind === 'character' && token.characterId === 'tuzemets');
  },

  nextTokenId(state) {
    const tokens = state && Array.isArray(state.tokens) ? state.tokens : [];
    return tokens.reduce((maxId, token) => (
      Number.isInteger(token.id) && token.id > maxId ? token.id : maxId
    ), -1) + 1;
  },

  joinCharacterAt(state, x, y, ownerId) {
    const cell = GameLogic.cellAt(state, x, y);
    const character = cell ? ISLAND_CHARACTERS[cell.typeId] : null;
    if (!character) return state;
    if (!Number.isInteger(ownerId) || !state.players.some((player) => player.id === ownerId)) return state;
    if (state.tokens.some((token) => (
      token.kind === 'character' && token.characterId === character.id
    ))) return state;
    return {
      ...state,
      tokens: [
        ...state.tokens,
        {
          id: GameLogic.nextTokenId(state),
          ownerId,
          kind: 'character',
          num: nextCrewNumber(state.tokens, ownerId),
          characterId: character.id,
          x,
          y,
          onShipId: null,
          cargo: [],
          dead: false,
          inWater: false,
          stuck: null,
          skipTurn: false,
          mustSwear: false,
          inCave: false,
          converted: false,
        },
      ],
    };
  },

  nextPlayerIndex(state) {
    if (state.mode && state.mode.developerMode) return state.activePlayerIndex;
    const activePlayer = state.players[state.activePlayerIndex];
    const activeShip = activePlayer
      ? state.ships.find((ship) => ship.ownerId === activePlayer.id)
      : null;
    if (!activeShip) {
      for (let step = 1; step <= state.players.length; step += 1) {
        const nextIndex = (state.activePlayerIndex + step) % state.players.length;
        const nextPlayer = state.players[nextIndex];
        if (nextPlayer && GameLogic.hasAliveTokens(state, nextPlayer.id)) return nextIndex;
      }
      return state.activePlayerIndex;
    }
    const presentSides = new Set(state.ships.map((ship) => ship.side));
    const startIndex = CLOCKWISE_SIDES.indexOf(activeShip.side);
    for (let step = 1; step <= CLOCKWISE_SIDES.length; step += 1) {
      const side = CLOCKWISE_SIDES[(startIndex + step) % CLOCKWISE_SIDES.length];
      if (!presentSides.has(side)) continue;
      const nextShip = state.ships.find((ship) => ship.side === side);
      const nextIndex = state.players.findIndex((player) => player.id === nextShip.ownerId);
      if (nextIndex !== -1 && GameLogic.hasAliveTokens(state, nextShip.ownerId)) return nextIndex;
    }
    return state.activePlayerIndex;
  },

  defaultShipHeading(side) {
    const index = CLOCKWISE_SIDES.indexOf(side);
    return index === -1 ? 'north' : CLOCKWISE_SIDES[(index + 1) % CLOCKWISE_SIDES.length];
  },

  isCellInBounds(_state, x, y) {
    return x >= 0 && y >= 0 && x < BOARD_SIZE && y < BOARD_SIZE && !isCornerCell(x, y);
  },

  tokensAt(state, x, y) {
    return state.tokens.filter((token) => !token.dead && token.x === x && token.y === y);
  },

  cellLootWithCargo(state, x, y) {
    const cell = GameLogic.cellAt(state, x, y);
    if (!cell || !cell.faceUp) return { coins: 0, crowns: 0 };
    const carried = GameLogic.tokensAt(state, x, y).reduce((totals, token) => {
      for (const item of tokenCargoArray(token)) {
        if (item === 'coin') totals.coins += 1;
        if (item === 'crown') totals.crowns += 1;
      }
      return totals;
    }, { coins: 0, crowns: 0 });
    return {
      coins: (cell.coins || 0) + carried.coins,
      crowns: (cell.crowns || 0) + carried.crowns,
    };
  },

  getShipById(state, shipId) {
    return state.ships.find((ship) => ship.id === shipId) || null;
  },

  shipAt(state, x, y) {
    return state.ships.find((ship) => ship.x === x && ship.y === y) || null;
  },

  tokensOnShip(state, shipId) {
    return state.tokens
      .filter((token) => !token.dead && token.onShipId === shipId)
      .sort((a, b) => a.id - b.id);
  },

  hasAliveTokens(state, playerId) {
    return state.tokens.some((token) => token.ownerId === playerId && !token.dead);
  },

  ownTokensOnShip(state, shipId) {
    const activePlayer = state.players[state.activePlayerIndex];
    return GameLogic.tokensOnShip(state, shipId)
      .filter((token) => token.ownerId === activePlayer.id);
  },

  ownPiratesOnShip(state, shipId) {
    return GameLogic.ownTokensOnShip(state, shipId)
      .filter((token) => GameLogic.isPirateToken(token))
      .sort((a, b) => {
        const aStarter = a.kind === 'pirate';
        const bStarter = b.kind === 'pirate';
        if (aStarter && bStarter) return a.num - b.num;
        if (aStarter !== bStarter) return aStarter ? -1 : 1;
        return a.id - b.id;
      });
  },

  sideIndexOf(ship) {
    return GameLogic.FRAME_SIDES[ship.side].positions
      .findIndex((position) => position.x === ship.x && position.y === ship.y);
  },

  landingCell(ship) {
    const sign = GameLogic.FRAME_SIDES[ship.side].sign;
    return ship.side === 'north' || ship.side === 'south'
      ? { x: ship.x, y: ship.y + sign }
      : { x: ship.x + sign, y: ship.y };
  },

  returnCells(ship) {
    const landing = GameLogic.landingCell(ship);
    const cells = [landing];
    if (ship.side === 'north' || ship.side === 'south') {
      cells.push({ x: landing.x - 1, y: landing.y }, { x: landing.x + 1, y: landing.y });
    } else {
      cells.push({ x: landing.x, y: landing.y - 1 }, { x: landing.x, y: landing.y + 1 });
    }
    return cells.filter((cell) => GameLogic.isCellInBounds(null, cell.x, cell.y));
  },

  isSelectedShipValid(state) {
    const ship = GameLogic.getShipById(state, state.selectedShipId);
    if (!ship) return false;
    return ship.ownerId === state.players[state.activePlayerIndex].id;
  },

  ownTokensAt(state, x, y) {
    const activePlayer = state.players[state.activePlayerIndex];
    return GameLogic.tokensAt(state, x, y)
      .filter((token) => token.ownerId === activePlayer.id)
      .sort((a, b) => a.id - b.id);
  },

  getTokenById(state, tokenId) {
    return state.tokens.find((token) => token.id === tokenId) || null;
  },

  isSelectedTokenValid(state) {
    const token = GameLogic.getTokenById(state, state.selectedTokenId);
    if (!token || token.dead) return false;
    return token.ownerId === state.players[state.activePlayerIndex].id;
  },

  /* ===== Вспомогательные методы модели ===== */

  _updateToken(state, tokenId, patch) {
    return {
      ...state,
      tokens: state.tokens.map((token) => (
        token.id === tokenId ? { ...token, ...patch } : token
      )),
    };
  },

  _updateCell(state, x, y, patch) {
    return {
      ...state,
      cells: state.cells.map((cell) => (
        cell.x === x && cell.y === y ? { ...cell, ...patch } : cell
      )),
    };
  },

  _killToken(state, tokenId) {
    return {
      ...state,
      tokens: state.tokens.map((token) => (
        token.id === tokenId ? { ...token, ...deadTokenFields() } : token
      )),
    };
  },

  _addStat(state, ownerId, key, amount) {
    if (!(amount > 0) || !state.stats[ownerId]) return state;
    return {
      ...state,
      stats: state.stats.map((playerStats, index) => (
        index === ownerId
          ? { ...playerStats, [key]: playerStats[key] + amount }
          : playerStats
      )),
    };
  },

  _isAllied(a, b) {
    return areAlliedOwners(a, b);
  },

  _enemyTokensAt(state, x, y, token) {
    return GameLogic.tokensAt(state, x, y)
      .filter((other) => other.id !== token.id && !GameLogic._isAllied(other.ownerId, token.ownerId));
  },

  _hasUntouchedPadreAt(state, x, y) {
    return GameLogic.tokensAt(state, x, y).some((other) => isUntouchedPadre(other));
  },

  /* Свой нетронутый Падре на клетке запрещает стоящему с ним пирату
   * атаковать врагов: он не выбирает клетку с врагом целью обычного хода. */
  _hasOwnUntouchedPadreAt(state, x, y, ownerId) {
    if (x == null || y == null) return false;
    return GameLogic.tokensAt(state, x, y)
      .some((other) => other.ownerId === ownerId && isUntouchedPadre(other));
  },

  _tokenAtPosition(state, tokenId) {
    return GameLogic.getTokenById(state, tokenId);
  },

  _positionKeyOfToken(token) {
    return tokenPositionKey(token);
  },

  _resolveCharacterMeeting(state, positionKey, ctx) {
    const tokensHere = state.tokens.filter((token) => (
      !token.dead && tokenPositionKey(token) === positionKey
    ));
    const padre = tokensHere.find((token) => isUntouchedPadre(token));
    const tuzemets = tokensHere.find((token) => isTuzemets(token));
    if (!padre || !tuzemets) return { state, occurred: false };
    let next = state;
    next = GameLogic._killToken(next, padre.id);
    next = GameLogic._killToken(next, tuzemets.id);
    ctx.significant = true;
    ctx.events.push('Падре и Туземец встретились и исчезли');
    return { state: next, occurred: true };
  },

  _dropCargoToCell(state, token, cell) {
    const items = tokenCargoArray(token);
    if (items.length === 0) return state;
    const currentCell = GameLogic.cellAt(state, cell.x, cell.y) || cell;
    let coins = currentCell.coins || 0;
    let crowns = currentCell.crowns || 0;
    for (const item of items) {
      if (item === 'coin') coins += 1;
      if (item === 'crown') crowns += 1;
    }
    return GameLogic._updateCell(state, cell.x, cell.y, { coins, crowns });
  },

  _knockOutToken(state, tokenId, destinationCell) {
    const token = GameLogic.getTokenById(state, tokenId);
    if (!token || token.dead) return state;
    const origin = token.x != null && token.y != null
      ? { onShipId: null, x: token.x, y: token.y }
      : null;
    let next = state;
    if (destinationCell) {
      next = GameLogic._dropCargoToCell(next, token, destinationCell);
    }
    const shipId = token.ownerId;
    next = GameLogic._updateToken(next, tokenId, {
      x: null,
      y: null,
      onShipId: shipId,
      cargo: [],
      inWater: false,
      stuck: null,
      skipTurn: false,
      mustSwear: false,
      inCave: false,
    });
    return GameLogic._consumeAirplaneOnLeave(next, origin, tokenId);
  },

  _captureTuzemets(state, tokenId, newOwnerId) {
    return GameLogic._updateToken(state, tokenId, {
      ownerId: newOwnerId,
      stuck: null,
      skipTurn: false,
      mustSwear: false,
      inCave: false,
    });
  },

  _boardToken(state, tokenId, shipId, ctx, options = {}) {
    const token = GameLogic.getTokenById(state, tokenId);
    if (!token || token.dead) return { state, dead: true };
    let next = GameLogic._updateToken(state, tokenId, {
      x: null,
      y: null,
      onShipId: shipId,
      inWater: false,
      inCave: false,
      stuck: null,
    });
    const meeting = GameLogic._resolveCharacterMeeting(next, `ship:${shipId}`, ctx);
    next = meeting.state;
    if (meeting.occurred) return { state: next, dead: true };
    const boarded = GameLogic.getTokenById(next, tokenId);
    if (!boarded || boarded.dead) return { state: next, dead: true };
    if (options.deliver !== false) {
      const value = tokenCargoValue(boarded);
      if (value > 0) {
        next = GameLogic._addStat(next, boarded.ownerId, 'gold', value);
        next = GameLogic._updateToken(next, tokenId, { cargo: [] });
      }
    }
    return { state: next, dead: false };
  },

  _placeTokenOnCell(state, tokenId, x, y) {
    const token = GameLogic.getTokenById(state, tokenId);
    if (!token) return state;
    const sameCell = token.x === x && token.y === y;
    const clearStuck = !sameCell && token.stuck && token.stuck.type === 'rotate';
    return GameLogic._updateToken(state, tokenId, {
      x,
      y,
      onShipId: null,
      inWater: false,
      inCave: false,
      stuck: clearStuck ? null : token.stuck,
    });
  },

  _hasOwnFighterAdjacent(state, token) {
    const own = state.tokens.filter((candidate) => (
      !candidate.dead
        && candidate.id !== token.id
        && candidate.ownerId === token.ownerId
        && GameLogic.isPirateToken(candidate)
    ));
    if (token.onShipId != null) {
      const ship = GameLogic.getShipById(state, token.onShipId);
      if (!ship) return false;
      return own.some((candidate) => (
        candidate.onShipId == null
          && candidate.x != null
          && candidate.y != null
          && Math.max(Math.abs(candidate.x - ship.x), Math.abs(candidate.y - ship.y)) === 1
          && GameLogic.isCellInBounds(state, candidate.x, candidate.y)
      ));
    }
    if (token.x == null || token.y == null) return false;
    return own.some((candidate) => (
      candidate.onShipId == null
        && candidate.x != null
        && candidate.y != null
        && Math.max(Math.abs(candidate.x - token.x), Math.abs(candidate.y - token.y)) === 1
    ));
  },

  _canTakeCargo(token, kind, cell) {
    if (!token || token.dead || isUntouchedPadre(token)) return false;
    if (kind === 'coin' && !(cell.coins > 0)) return false;
    if (kind === 'crown' && !(cell.crowns > 0)) return false;
    const cargo = tokenCargoArray(token);
    if (isTuzemets(token)) return kind === 'coin' && cargo.length < 2;
    return cargo.length === 0;
  },

  _cellHasEnemyTokens(state, x, y, token) {
    return GameLogic._enemyTokensAt(state, x, y, token).length > 0;
  },

  _arrowOptionsForToken(state, token, cell) {
    const options = [];
    const seen = new Set();
    for (const direction of arrowDirections(cell)) {
      let tx = cell.x + direction.dx;
      let ty = cell.y + direction.dy;
      if (isCornerCell(tx, ty)) {
        const exit = cornerExitWaterCell(cell, tx, ty, direction.dx, direction.dy);
        tx = exit.x;
        ty = exit.y;
      }
      if (isWaterCell(tx, ty)) {
        const key = `${tx},${ty}`;
        if (!seen.has(key)) {
          seen.add(key);
          options.push({ x: tx, y: ty });
        }
        continue;
      }
      if (!GameLogic.isCellInBounds(state, tx, ty)) continue;
      const target = GameLogic.cellAt(state, tx, ty);
      if (!target) continue;
      if (hasCargo(token)) {
        if (!target.faceUp) continue;
        if (target.typeId === 'fort' || target.typeId === 'fort-aborigine' || target.typeId === 'jungle') continue;
        if (GameLogic._cellHasEnemyTokens(state, tx, ty, token)) continue;
      }
      const key = `${tx},${ty}`;
      if (!seen.has(key)) {
        seen.add(key);
        options.push({ x: tx, y: ty });
      }
    }
    return options;
  },

  _arrowLeadsToClosedForCarrier(state, token, cell) {
    if (!hasCargo(token)) return false;
    for (const direction of arrowDirections(cell)) {
      let tx = cell.x + direction.dx;
      let ty = cell.y + direction.dy;
      if (isCornerCell(tx, ty)) {
        const exit = cornerExitWaterCell(cell, tx, ty, direction.dx, direction.dy);
        tx = exit.x;
        ty = exit.y;
      }
      if (isWaterCell(tx, ty)) continue;
      if (!GameLogic.isCellInBounds(state, tx, ty)) continue;
      const target = GameLogic.cellAt(state, tx, ty);
      if (target && !target.faceUp) return true;
    }
    return false;
  },

  _horseOptionsForToken(state, token, cell) {
    const moves = [
      [2, 1], [2, -1], [-2, 1], [-2, -1],
      [1, 2], [1, -2], [-1, 2], [-1, -2],
    ];
    const options = [];
    for (const [dx, dy] of moves) {
      const tx = cell.x + dx;
      const ty = cell.y + dy;
      if (!GameLogic.isCellInBounds(state, tx, ty)) continue;
      const target = GameLogic.cellAt(state, tx, ty);
      if (!target) continue;
      if (hasCargo(token)) {
        if (!target.faceUp) continue;
        if (target.typeId === 'fort' || target.typeId === 'fort-aborigine' || target.typeId === 'jungle') continue;
        if (GameLogic._cellHasEnemyTokens(state, tx, ty, token)) continue;
      }
      options.push({ x: tx, y: ty });
    }
    return options;
  },

  _caveExitsForToken(state, token, currentCell) {
    const openCaves = state.cells.filter((cell) => cell.typeId === 'cave' && cell.faceUp);
    return openCaves.filter((cell) => {
      if (cell.x === currentCell.x && cell.y === currentCell.y) return false;
      return !GameLogic._cellHasEnemyTokens(state, cell.x, cell.y, token);
    });
  },

  _rotateStepOf(token) {
    if (token && token.stuck && token.stuck.type === 'rotate') return token.stuck.step;
    return 1;
  },

  _canOrdinaryEnterLand(state, token, tx, ty) {
    const cell = GameLogic.cellAt(state, tx, ty);
    if (!cell || !GameLogic.isCellInBounds(state, tx, ty)) return false;
    const closed = !cell.faceUp;
    const enemies = GameLogic._enemyTokensAt(state, tx, ty, token);
    const originCell = token.x != null && token.y != null ? GameLogic.cellAt(state, token.x, token.y) : null;
    const originIsJungle = Boolean(originCell && originCell.faceUp && originCell.typeId === 'jungle');
    const isFort = cell.typeId === 'fort' || cell.typeId === 'fort-aborigine';
    const isJungle = cell.typeId === 'jungle';
    if (hasCargo(token)) {
      if (closed || isFort || isJungle) return false;
      if (enemies.length > 0) return false;
      if (isArrowType(cell.typeId) && GameLogic._arrowLeadsToClosedForCarrier(state, token, cell)) return false;
      if (cell.typeId === 'horse') {
        if (GameLogic._horseOptionsForToken(state, token, cell).length === 0) return false;
      }
      return true;
    }
    if (closed) return true;
    if (isFort && enemies.length > 0) return false;
    if (enemies.length > 0) {
      if (isJungle) {
        return GameLogic.isPirateToken(token);
      }
      if (!GameLogic.isPirateToken(token)) return false;
      if (originIsJungle) return false;
      if (GameLogic._hasOwnUntouchedPadreAt(state, token.x, token.y, token.ownerId)) return false;
      if (GameLogic._hasUntouchedPadreAt(state, tx, ty)) return false;
      if (isFort) return false;
      return true;
    }
    return true;
  },

  /* Цели свободного перемещения режима разработчика: все клетки острова,
   * все водные клетки и свой корабль. Текущая позиция токена не цель. */
  getFreeMoveTargets(state, tokenId = state && state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return [];
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return [];
    const ownShip = state.ships.find((ship) => ship.ownerId === token.ownerId);
    const currentKey = token.onShipId != null && ownShip
      ? `${ownShip.x},${ownShip.y}`
      : `${token.x},${token.y}`;
    const targets = [];
    const keys = new Set();
    const addTarget = (x, y) => {
      const key = `${x},${y}`;
      if (keys.has(key) || key === currentKey) return;
      keys.add(key);
      targets.push({ x, y });
    };
    for (const cell of state.cells) addTarget(cell.x, cell.y);
    for (const cell of WATER_CELLS) addTarget(cell.x, cell.y);
    if (ownShip) addTarget(ownShip.x, ownShip.y);
    return targets;
  },

  /* Снимает признак used со всех клеток, не меняя тип, лицо, поворот и лут. */
  resetUsed(state) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    if (!state.cells.some((cell) => cell.used || cell.peeked)) return state;
    return {
      ...state,
      cells: state.cells.map((cell) => (
        cell.used || cell.peeked ? { ...cell, used: false, peeked: false } : cell
      )),
    };
  },

  isMoveValid(state, toX, toY, options = {}) {
    if (!state || state.gameOver || state.pendingChoice) return false;
    if (!GameLogic.isSelectedTokenValid(state)) return false;
    const token = GameLogic.getTokenById(state, state.selectedTokenId);
    if (!token || token.dead || token.skipTurn || token.mustSwear || token.inCave) return false;
    if (options && options.freeMove) {
      if (!Number.isInteger(toX) || !Number.isInteger(toY)) return false;
      if (GameLogic.isWaterCell(toX, toY)) {
        const ship = GameLogic.shipAt(state, toX, toY);
        if (ship && !GameLogic._isAllied(ship.ownerId, token.ownerId)) return false;
        if (token.onShipId != null && ship && ship.id === token.onShipId) return false;
        return true;
      }
      if (!GameLogic.isCellInBounds(state, toX, toY)) return false;
      return !(token.onShipId == null && token.x === toX && token.y === toY);
    }
    if (token.stuck != null) {
      if (token.stuck.type === 'pitfall') return false;
      if (token.stuck.type === 'rotate') {
        const cell = token.x != null ? GameLogic.cellAt(state, token.x, token.y) : null;
        const total = cell ? GameLogic.cellFaceCount(cell) : null;
        if (total == null || token.stuck.step < total) return false;
      } else {
        return false;
      }
    }
    if (token.onShipId != null) {
      const ship = GameLogic.getShipById(state, token.onShipId);
      const landing = ship ? GameLogic.landingCell(ship) : null;
      if (!landing || landing.x !== toX || landing.y !== toY) return false;
      return GameLogic._canOrdinaryEnterLand(state, token, toX, toY);
    }
    if (token.inWater) {
      if (!GameLogic.isWaterCell(toX, toY)) return false;
      if (token.x === toX && token.y === toY) {
        const shipHere = GameLogic.shipAt(state, toX, toY);
        return Boolean(shipHere && GameLogic._isAllied(shipHere.ownerId, token.ownerId));
      }
      const neighbor = GameLogic.waterNeighbors(token.x, token.y)
        .some((cell) => cell.x === toX && cell.y === toY);
      if (!neighbor) return false;
      return true;
    }
    if (!GameLogic.isCellInBounds(state, toX, toY)) return false;
    const dx = Math.abs(toX - token.x);
    const dy = Math.abs(toY - token.y);
    if (Math.max(dx, dy) !== 1) return false;
    return GameLogic._canOrdinaryEnterLand(state, token, toX, toY);
  },

  selectToken(state, tokenId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return state;
    if (token.skipTurn) return state;
    if (token.inCave) {
      const cell = token.x != null ? GameLogic.cellAt(state, token.x, token.y) : null;
      if (cell) {
        const exits = GameLogic._caveExitsForToken(state, token, cell);
        if (exits.length === 1) {
          const ctx = {
            visited: [],
            vector: null,
            origin: { onShipId: null, x: token.x, y: token.y, inWater: false },
            events: [],
            significant: false,
            newSkipIds: [],
            previews: [],
            openedCells: [],
          };
          GameLogic._recordPreview(state, ctx);
          let next = GameLogic._updateToken(state, token.id, {
            x: exits[0].x,
            y: exits[0].y,
            inCave: false,
          });
          const meeting = GameLogic._resolveCharacterMeeting(next, `cell:${exits[0].x},${exits[0].y}`, ctx);
          next = meeting.state;
          const finalState = GameLogic._finalizeAction(next, {
            ...ctx,
            fallbackEvent: `${activePlayer.name}: «${GameLogic.tokenName(token)}» прошёл через пещеру`,
          });
          GameLogic._registerPreviews(finalState, ctx);
          return GameLogic._registerHints(finalState, ctx);
        }
        if (exits.length > 1) {
          return {
            ...state,
            selectedTokenId: null,
            selectedShipId: null,
            pendingChoice: {
              tokenId: token.id,
              kind: 'cave',
              options: exits.map((cell) => ({ x: cell.x, y: cell.y })),
              picked: null,
              selected: [],
              candidate: null,
              chain: {
                visited: [],
                vector: null,
                origin: { onShipId: null, x: token.x, y: token.y, inWater: false },
              },
            },
          };
        }
      }
    }
    return {
      ...state,
      selectedShipId: null,
      selectedTokenId: state.selectedTokenId === tokenId ? null : tokenId,
    };
  },

  selectShip(state, shipId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    const ship = GameLogic.getShipById(state, shipId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!ship || !activePlayer || ship.ownerId !== activePlayer.id) return state;
    if (state.selectedShipId === shipId) {
      return { ...state, selectedShipId: null, selectedTokenId: null };
    }
    const pirates = GameLogic.ownPiratesOnShip(state, shipId)
      .filter((token) => !token.skipTurn);
    return {
      ...state,
      selectedShipId: shipId,
      selectedTokenId: pirates.length > 0 ? pirates[0].id : null,
    };
  },

  selectTokenAt(state, x, y) {
    const ownTokens = GameLogic.ownTokensAt(state, x, y);
    if (ownTokens.length !== 1) return state;
    return GameLogic.selectToken(state, ownTokens[0].id);
  },

  getCargoActions(state, tokenId = state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return [];
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return [];
    if (token.skipTurn) return [];
    if (token.mustSwear) return ['swear'];
    const actions = [];
    const playerStats = state.stats[token.ownerId];
    const hasRum = GameLogic.hasInfiniteRum(state) || Boolean(playerStats && playerStats.rum > 0);
    if (token.stuck != null) {
      if (hasRum) actions.push('use-rum');
      if (token.stuck.type === 'rotate') {
        const cell = token.x != null ? GameLogic.cellAt(state, token.x, token.y) : null;
        const total = cell ? GameLogic.cellFaceCount(cell) : null;
        if (total != null && token.stuck.step < total) actions.push('advance');
      }
    }
    if (token.inCave || token.inWater) {
      if ((isTuzemets(token) || isUntouchedPadre(token))
        && hasRum && !token.inWater
        && GameLogic._hasOwnFighterAdjacent(state, token)) {
        actions.push('give-rum');
      }
      return actions;
    }
    if (token.onShipId != null) {
      if ((isTuzemets(token) || isUntouchedPadre(token))
        && hasRum
        && GameLogic._hasOwnFighterAdjacent(state, token)) {
        actions.push('give-rum');
      }
      return actions;
    }
    if (token.x == null || token.y == null) return actions;
    const cell = GameLogic.cellAt(state, token.x, token.y);
    if (!cell || !cell.faceUp) return actions;
    if ((isTuzemets(token) || isUntouchedPadre(token))
      && hasRum
      && GameLogic._hasOwnFighterAdjacent(state, token)) {
      actions.push('give-rum');
    }
    if (hasCargo(token)) {
      if (GameLogic.canLeaveCargoOnCell(cell)) actions.push('drop');
      /* Туземец с одной монетой может взять вторую, не оставляя первую. */
      if (GameLogic._canTakeCargo(token, 'coin', cell)) actions.push('take-coin');
    } else {
      if (GameLogic._canTakeCargo(token, 'coin', cell)) actions.push('take-coin');
      if (GameLogic._canTakeCargo(token, 'crown', cell)) actions.push('take-crown');
    }
    if (cell.typeId === 'airplane' && !cell.used) actions.push('use-airplane');
    return actions;
  },

  useAirplane(state, tokenId = state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return state;
    if (token.skipTurn || token.mustSwear || token.inCave || token.inWater) return state;
    if (token.onShipId != null || token.x == null || token.y == null) return state;
    const cell = GameLogic.cellAt(state, token.x, token.y);
    if (!cell || !cell.faceUp || cell.typeId !== 'airplane' || cell.used) return state;
    const pending = {
      tokenId,
      kind: 'airplane',
      options: state.cells.map((candidate) => ({ x: candidate.x, y: candidate.y })),
      picked: null,
      selected: [],
      candidate: null,
    };
    return {
      ...GameLogic._setPending(state, pending, null),
      selectedTokenId: null,
      selectedShipId: null,
    };
  },

  takeCargo(state, kind, tokenId = state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    if (kind !== 'coin' && kind !== 'crown') return state;
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return state;
    if (token.skipTurn || token.mustSwear || token.inCave || token.inWater) return state;
    if (token.onShipId != null || token.x == null || token.y == null) return state;
    const cell = GameLogic.cellAt(state, token.x, token.y);
    if (!cell || !cell.faceUp || !GameLogic._canTakeCargo(token, kind, cell)) return state;
    const cells = state.cells.map((candidate) => {
      if (candidate !== cell) return candidate;
      return kind === 'coin'
        ? { ...candidate, coins: candidate.coins - 1 }
        : { ...candidate, crowns: candidate.crowns - 1 };
    });
    const tokens = state.tokens.map((candidate) => (
      candidate.id === token.id
        ? { ...candidate, cargo: [...tokenCargoArray(candidate), kind] }
        : candidate
    ));
    let next = GameLogic.recomputeGoldOnBoard({ ...state, cells, tokens, notice: null });
    next = GameLogic._checkGameOver(next);
    return next;
  },

  dropCargo(state, tokenId = state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return state;
    if (token.skipTurn || token.mustSwear || token.inCave || token.inWater) return state;
    if (token.onShipId != null || token.x == null || token.y == null) return state;
    const cell = GameLogic.cellAt(state, token.x, token.y);
    if (!GameLogic.canLeaveCargoOnCell(cell)) return state;
    const cargo = tokenCargoArray(token);
    if (cargo.length === 0) return state;
    const item = cargo[cargo.length - 1];
    const cells = state.cells.map((candidate) => {
      if (candidate !== cell) return candidate;
      return item === 'coin'
        ? { ...candidate, coins: candidate.coins + 1 }
        : { ...candidate, crowns: candidate.crowns + 1 };
    });
    const tokens = state.tokens.map((candidate) => (
      candidate.id === token.id
        ? { ...candidate, cargo: cargo.slice(0, -1) }
        : candidate
    ));
    let next = GameLogic.recomputeGoldOnBoard({ ...state, cells, tokens, notice: null });
    next = GameLogic._checkGameOver(next);
    return next;
  },

  useRum(state, tokenId = state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return state;
    if (token.skipTurn || token.mustSwear || token.inCave) return state;
    if (token.stuck == null) return state;
    const playerStats = state.stats[token.ownerId];
    const infiniteRum = GameLogic.hasInfiniteRum(state);
    if (!infiniteRum && (!playerStats || !(playerStats.rum > 0))) return state;
    const stats = infiniteRum
      ? state.stats
      : state.stats.map((candidateStats, index) => (
        index === token.ownerId
          ? { ...candidateStats, rum: candidateStats.rum - 1 }
          : candidateStats
      ));
    const tokens = state.tokens.map((candidate) => (
      candidate.id === token.id ? { ...candidate, stuck: null } : candidate
    ));
    let next = { ...state, tokens, stats, notice: null };
    next = GameLogic._checkGameOver(next);
    return next;
  },

  giveRum(state, tokenId = state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return state;
    if (!isTuzemets(token) && !isUntouchedPadre(token)) return state;
    if (token.inWater || token.skipTurn || token.mustSwear) return state;
    const playerStats = state.stats[token.ownerId];
    const infiniteRum = GameLogic.hasInfiniteRum(state);
    if (!infiniteRum && (!playerStats || !(playerStats.rum > 0))) return state;
    if (!GameLogic._hasOwnFighterAdjacent(state, token)) return state;
    const stats = infiniteRum
      ? state.stats
      : state.stats.map((candidateStats, index) => (
        index === token.ownerId
          ? { ...candidateStats, rum: candidateStats.rum - 1 }
          : candidateStats
      ));
    let next = { ...state, stats };
    let event = '';
    if (isTuzemets(token)) {
      next = GameLogic._killToken(next, token.id);
      event = `${activePlayer.name}: Туземец выпил ром и ушёл`;
    } else {
      next = GameLogic._updateToken(next, token.id, { converted: true, cargo: [] });
      event = `${activePlayer.name}: Падре превратился в пирата`;
    }
    next = GameLogic.recomputeGoldOnBoard({
      ...next,
      lastEvent: event,
      notice: event,
      selectedTokenId: null,
    });
    next = GameLogic._checkGameOver(next);
    return next;
  },

  _resolveCombatOnLand(state, tokenId, cell, ctx) {
    const token = GameLogic.getTokenById(state, tokenId);
    if (!token || token.dead) return { state, dead: true };
    let enemies = GameLogic._enemyTokensAt(state, cell.x, cell.y, token);
    if (enemies.length === 0) return { state, dead: false };
    if (cell.typeId === 'jungle') return { state, dead: false };
    if (/^rotate-/.test(cell.typeId)) {
      enemies = enemies.filter((enemy) => GameLogic._rotateStepOf(enemy) === 1);
      if (enemies.length === 0) return { state, dead: false };
    }
    const isFort = cell.typeId === 'fort' || cell.typeId === 'fort-aborigine';
    if (isFort) {
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} погиб при входе во вражескую крепость`);
      return { state: GameLogic._killToken(state, tokenId), dead: true };
    }
    if (enemies.some((enemy) => isUntouchedPadre(enemy))) {
      if (isTuzemets(token)) {
        const meet = GameLogic._resolveCharacterMeeting(state, `cell:${cell.x},${cell.y}`, ctx);
        return { state: meet.state, dead: true };
      }
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} погиб, коснувшись Падре`);
      return { state: GameLogic._killToken(state, tokenId), dead: true };
    }
    if (!GameLogic.isPirateToken(token)) {
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} погиб при вынужденном входе к врагам`);
      return { state: GameLogic._killToken(state, tokenId), dead: true };
    }
    if (hasCargo(token)) {
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} погиб: с грузом нельзя атаковать`);
      return { state: GameLogic._killToken(state, tokenId), dead: true };
    }
    if (cell.typeId === 'cannibal' && enemies.some((enemy) => isTuzemets(enemy))) {
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} погиб от людоеда; Туземец остался`);
      return { state: GameLogic._killToken(state, tokenId), dead: true };
    }
    let next = state;
    let knocked = 0;
    for (const enemy of enemies) {
      if (isTuzemets(enemy)) {
        next = GameLogic._captureTuzemets(next, enemy.id, token.ownerId);
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(token)} захватил Туземца`);
      } else if (GameLogic.isPirateToken(enemy)) {
        next = GameLogic._knockOutToken(next, enemy.id, cell);
        knocked += 1;
      } else {
        next = GameLogic._killToken(next, enemy.id);
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(enemy)} погиб`);
      }
    }
    if (knocked > 0) {
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} побил врагов (${knocked})`);
    }
    return { state: next, dead: false };
  },

  _enterWater(state, tokenId, x, y, ctx) {
    const token = GameLogic.getTokenById(state, tokenId);
    if (!token || token.dead) return { state, dead: true };
    let next = GameLogic._updateToken(state, tokenId, {
      x,
      y,
      onShipId: null,
      inWater: true,
      inCave: false,
      stuck: null,
    });
    let current = GameLogic.getTokenById(next, tokenId);
    if (hasCargo(current)) {
      next = GameLogic._updateToken(next, tokenId, { cargo: [] });
    }
    const ship = GameLogic.shipAt(next, x, y);
    if (ship) {
      if (GameLogic._isAllied(ship.ownerId, current.ownerId)) {
        const boarded = GameLogic._boardToken(next, tokenId, ship.id, ctx, { deliver: true });
        return { state: boarded.state, dead: boarded.dead };
      }
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(current)} погиб от вражеского корабля`);
      return { state: GameLogic._killToken(next, tokenId), dead: true };
    }
    const enemies = GameLogic._enemyTokensAt(next, x, y, current);
    if (isTuzemets(current)) {
      if (enemies.some((enemy) => isUntouchedPadre(enemy))) {
        const meet = GameLogic._resolveCharacterMeeting(next, `water:${x},${y}`, ctx);
        return { state: meet.state, dead: true };
      }
      if (enemies.length > 0) {
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(current)} погиб в воде`);
        return { state: GameLogic._killToken(next, tokenId), dead: true };
      }
    } else if (isUntouchedPadre(current)) {
      if (enemies.some((enemy) => isTuzemets(enemy))) {
        const meet = GameLogic._resolveCharacterMeeting(next, `water:${x},${y}`, ctx);
        return { state: meet.state, dead: true };
      }
      if (enemies.length > 0) {
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(current)} погиб в воде`);
        return { state: GameLogic._killToken(next, tokenId), dead: true };
      }
    } else if (GameLogic.isPirateToken(current)) {
      if (enemies.some((enemy) => isUntouchedPadre(enemy))) {
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(current)} погиб, наткнувшись на Падре`);
        return { state: GameLogic._killToken(next, tokenId), dead: true };
      }
      for (const enemy of enemies) {
        if (isTuzemets(enemy)) {
          next = GameLogic._captureTuzemets(next, enemy.id, current.ownerId);
          ctx.significant = true;
          ctx.events.push(`${GameLogic.tokenName(current)} захватил Туземца`);
        } else {
          next = GameLogic._killToken(next, enemy.id);
          ctx.significant = true;
          ctx.events.push(`${GameLogic.tokenName(enemy)} погиб в воде`);
        }
      }
    } else {
      if (enemies.length > 0) {
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(current)} погиб в воде`);
        return { state: GameLogic._killToken(next, tokenId), dead: true };
      }
    }
    const meeting = GameLogic._resolveCharacterMeeting(next, `water:${x},${y}`, ctx);
    next = meeting.state;
    const after = GameLogic.getTokenById(next, tokenId);
    return { state: next, dead: Boolean(after && after.dead) };
  },

  _applyCellEffect(state, tokenId, cell, meta, ctx) {
    let token = GameLogic.getTokenById(state, tokenId);
    if (!token || token.dead) return { state, dead: true };
    const typeId = cell.typeId;
    if (typeId === 'cannibal') {
      if (isTuzemets(token)) return { state, dead: false };
      ctx.significant = true;
      const withCargo = hasCargo(token) ? ' вместе с грузом' : '';
      const tuzemetsHere = GameLogic.tokensAt(state, cell.x, cell.y)
        .some((other) => other.id !== tokenId && isTuzemets(other));
      const tuzemetsNote = tuzemetsHere ? '; Туземец остался' : '';
      ctx.events.push(`${GameLogic.tokenName(token)} съеден людоедом${withCargo}${tuzemetsNote}`);
      return { state: GameLogic._killToken(state, tokenId), dead: true };
    }
    if (typeId === 'pitfall') {
      const others = GameLogic.tokensAt(state, cell.x, cell.y)
        .filter((other) => other.id !== tokenId);
      const ownHere = others.some((other) => GameLogic._isAllied(other.ownerId, token.ownerId));
      if (ownHere) {
        let next = state;
        for (const other of others) {
          if (GameLogic._isAllied(other.ownerId, token.ownerId) && other.stuck && other.stuck.type === 'pitfall') {
            next = GameLogic._updateToken(next, other.id, { stuck: null });
          }
        }
        next = GameLogic._updateToken(next, tokenId, { stuck: null });
        return { state: next, dead: false };
      }
      if (isTuzemets(token)) return { state, dead: false };
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} попал в капкан`);
      return { state: GameLogic._updateToken(state, tokenId, { stuck: { type: 'pitfall' } }), dead: false };
    }
    if (/^rotate-[2-5]$/.test(typeId)) {
      if (isTuzemets(token)) return { state: GameLogic._updateToken(state, tokenId, { stuck: null }), dead: false };
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} встал на ступеньки`);
      return { state: GameLogic._updateToken(state, tokenId, { stuck: { type: 'rotate', step: 1 } }), dead: false };
    }
    if (typeId === 'ice') {
      if (!ctx.vector) return { state, dead: false };
      let tx = cell.x + ctx.vector.dx;
      let ty = cell.y + ctx.vector.dy;
      if (isCornerCell(tx, ty)) {
        const exit = cornerExitWaterCell(cell, tx, ty, ctx.vector.dx, ctx.vector.dy);
        tx = exit.x;
        ty = exit.y;
      }
      if (!isWaterCell(tx, ty) && !GameLogic.isCellInBounds(state, tx, ty)) {
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(token)} погиб за пределами поля`);
        return { state: GameLogic._killToken(state, tokenId), dead: true };
      }
      GameLogic._recordPreview(state, ctx);
      ctx.visited = [...ctx.visited, `${cell.x},${cell.y}`];
      ctx.forced = true;
      return GameLogic._resolveEntry(state, tokenId, tx, ty, ctx);
    }
    if (isArrowType(typeId)) {
      const options = GameLogic._arrowOptionsForToken(state, token, cell);
      if (options.length === 0) return { state, dead: false };
      const visited = [...ctx.visited, `${cell.x},${cell.y}`];
      if (options.length === 1) {
        const option = options[0];
        const vector = {
          dx: Math.sign(option.x - cell.x),
          dy: Math.sign(option.y - cell.y),
        };
        GameLogic._recordPreview(state, ctx);
        ctx.visited = visited;
        ctx.vector = vector;
        ctx.forced = true;
        return GameLogic._resolveEntry(state, tokenId, option.x, option.y, ctx);
      }
      const pending = {
        tokenId,
        kind: 'arrow',
        options,
        picked: null,
        selected: [],
        candidate: null,
        chain: { visited, vector: null, origin: ctx.origin },
      };
      return {
        state: GameLogic._setPending(state, pending, ctx),
        dead: false,
        pending: true,
      };
    }
    if (typeId === 'horse') {
      const options = GameLogic._horseOptionsForToken(state, token, cell);
      if (options.length === 0) return { state, dead: false };
      const visited = [...ctx.visited, `${cell.x},${cell.y}`];
      if (options.length === 1) {
        const option = options[0];
        GameLogic._recordPreview(state, ctx);
        ctx.visited = visited;
        ctx.vector = { dx: option.x - cell.x, dy: option.y - cell.y };
        ctx.forced = true;
        return GameLogic._resolveEntry(state, tokenId, option.x, option.y, ctx);
      }
      const pending = {
        tokenId,
        kind: 'horse',
        options,
        picked: null,
        selected: [],
        candidate: null,
        chain: { visited, vector: null, origin: ctx.origin },
      };
      return {
        state: GameLogic._setPending(state, pending, ctx),
        dead: false,
        pending: true,
      };
    }
    if (typeId === 'crocodile') {
      const back = ctx.previous || ctx.origin;
      if (back && back.onShipId != null) {
        GameLogic._recordPreview(state, ctx);
        const boarded = GameLogic._boardToken(state, tokenId, back.onShipId, ctx, { deliver: true });
        ctx.events.push(`${GameLogic.tokenName(token)} вернулся на корабль`);
        return { state: boarded.state, dead: boarded.dead };
      }
      if (back && Number.isInteger(back.x) && Number.isInteger(back.y)) {
        GameLogic._recordPreview(state, ctx);
        let next = GameLogic._placeTokenOnCell(state, tokenId, back.x, back.y);
        if (back.inWater) {
          next = GameLogic._updateToken(next, tokenId, { inWater: true });
        }
        if (back.stuck) {
          next = GameLogic._updateToken(next, tokenId, { stuck: back.stuck });
        }
        const key = back.inWater ? `water:${back.x},${back.y}` : `cell:${back.x},${back.y}`;
        const meet = GameLogic._resolveCharacterMeeting(next, key, ctx);
        ctx.events.push(`${GameLogic.tokenName(token)} вернулся с клетки крокодила`);
        return { state: meet.state, dead: false };
      }
      return { state, dead: false };
    }
    if (typeId === 'balloon') {
      const shipId = token.ownerId;
      GameLogic._recordPreview(state, ctx);
      const boarded = GameLogic._boardToken(state, tokenId, shipId, ctx, { deliver: true });
      return { state: boarded.state, dead: boarded.dead };
    }
    if (typeId === 'gun') {
      const direction = arrowDirections({ typeId: 'gun', rotation: cell.rotation || 0 })[0] || { dx: 1, dy: 0 };
      let tx = cell.x + direction.dx;
      let ty = cell.y + direction.dy;
      while (!isWaterCell(tx, ty)) {
        tx += direction.dx;
        ty += direction.dy;
        if (tx < -1 || tx > BOARD_SIZE || ty < -1 || ty > BOARD_SIZE) {
          ctx.significant = true;
          ctx.events.push(`${GameLogic.tokenName(token)} погиб от выстрела пушки`);
          return { state: GameLogic._killToken(state, tokenId), dead: true };
        }
      }
      const ship = GameLogic.shipAt(state, tx, ty);
      if (ship) {
        if (GameLogic._isAllied(ship.ownerId, token.ownerId)) {
          GameLogic._recordPreview(state, ctx);
          const boarded = GameLogic._boardToken(state, tokenId, ship.id, ctx, { deliver: true });
          return { state: boarded.state, dead: boarded.dead };
        }
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(token)} погиб от вражеского корабля`);
        return { state: GameLogic._killToken(state, tokenId), dead: true };
      }
      GameLogic._recordPreview(state, ctx);
      const moved = GameLogic._updateToken(state, tokenId, { x: cell.x, y: cell.y, onShipId: null, inWater: false });
      return GameLogic._enterWater(moved, tokenId, tx, ty, ctx);
    }
    if (typeId === 'keg') {
      if (meta.wasClosed) {
        ctx.newSkipIds.push(tokenId);
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(token)} открыл ромовую бочку и пропускает ход`);
        return { state: GameLogic._updateToken(state, tokenId, { skipTurn: true }), dead: false };
      }
      return { state, dead: false };
    }
    if (typeId === 'caramba') {
      (ctx.shared || ctx).mustSwearTokenId = tokenId;
      return { state: GameLogic._updateToken(state, tokenId, { mustSwear: true }), dead: false };
    }
    if (typeId === 'airplane') {
      return { state, dead: false };
    }
    if (typeId === 'lighthouse') {
      if (cell.used) return { state, dead: false };
      let next = GameLogic._updateCell(state, cell.x, cell.y, { used: true });
      const options = next.cells
        .filter((candidate) => !candidate.faceUp && !candidate.peeked)
        .map((candidate) => ({ x: candidate.x, y: candidate.y }));
      if (options.length === 0) return { state: next, dead: false };
      const pending = {
        tokenId,
        kind: 'lighthouse',
        options,
        picked: null,
        selected: [],
        candidate: null,
        awaitingContinue: false,
      };
      return { state: GameLogic._setPending(next, pending, ctx), dead: false, pending: true };
    }
    if (typeId === 'cave') {
      const openCaves = state.cells.filter((candidate) => candidate.typeId === 'cave' && candidate.faceUp);
      if (openCaves.length === 1) {
        return { state: GameLogic._updateToken(state, tokenId, { inCave: true }), dead: false };
      }
      if (meta.wasClosed && openCaves.length === 2) {
        const other = openCaves.find((candidate) => !(candidate.x === cell.x && candidate.y === cell.y));
        let next = state;
        if (other) {
          GameLogic._recordPreview(state, ctx);
          const waiting = GameLogic.tokensAt(next, other.x, other.y)
            .filter((candidate) => candidate.inCave);
          for (const waitingToken of waiting) {
            next = GameLogic._updateToken(next, waitingToken.id, {
              x: cell.x,
              y: cell.y,
              inCave: false,
            });
          }
          next = GameLogic._updateToken(next, tokenId, {
            x: other.x,
            y: other.y,
            inCave: false,
          });
          const meet = GameLogic._resolveCharacterMeeting(next, `cell:${other.x},${other.y}`, ctx);
          next = meet.state;
          ctx.significant = true;
          ctx.events.push('Пещеры соединились подземным ходом');
        }
        return { state: next, dead: false };
      }
      const exits = GameLogic._caveExitsForToken(state, token, cell);
      if (exits.length === 0) {
        return { state: GameLogic._updateToken(state, tokenId, { inCave: true }), dead: false };
      }
      if (exits.length === 1) {
        GameLogic._recordPreview(state, ctx);
        let next = GameLogic._updateToken(state, tokenId, {
          x: exits[0].x,
          y: exits[0].y,
          inCave: false,
        });
        const meet = GameLogic._resolveCharacterMeeting(next, `cell:${exits[0].x},${exits[0].y}`, ctx);
        next = meet.state;
        return { state: next, dead: false };
      }
      const pending = {
        tokenId,
        kind: 'cave',
        options: exits.map((exit) => ({ x: exit.x, y: exit.y })),
        picked: null,
        selected: [],
        candidate: null,
        chain: { visited: [], vector: null, origin: { onShipId: null, x: cell.x, y: cell.y, inWater: false } },
      };
      return {
        state: GameLogic._setPending(
          GameLogic._updateToken(state, tokenId, { inCave: true }),
          pending,
          ctx,
        ),
        dead: false,
        pending: true,
      };
    }
    if (typeId === 'earthquake') {
      if (cell.used) return { state, dead: false };
      let next = GameLogic._updateCell(state, cell.x, cell.y, { used: true });
      const options = next.cells.filter((candidate) => (
        !GameLogic.tokensAt(next, candidate.x, candidate.y).length
        && candidate.coins === 0
        && candidate.crowns === 0
      )).map((candidate) => ({ x: candidate.x, y: candidate.y }));
      if (options.length < 2) return { state: next, dead: false };
      const pending = {
        tokenId,
        kind: 'earthquake',
        options,
        picked: null,
        selected: [],
        candidate: null,
      };
      return { state: GameLogic._setPending(next, pending, ctx), dead: false, pending: true };
    }
    return { state, dead: false };
  },

  _setPending(state, pending, ctx) {
    const enriched = { ...pending };
    if (ctx && ctx.events && ctx.events.length > 0) enriched.events = [...ctx.events];
    if (ctx && ctx.significant) enriched.significant = true;
    if (ctx && ctx.newSkipIds && ctx.newSkipIds.length > 0) enriched.newSkipIds = [...ctx.newSkipIds];
    const mustSwear = ctx && ctx.shared
      ? ctx.shared.mustSwearTokenId
      : (ctx ? ctx.mustSwearTokenId : null);
    if (mustSwear != null) enriched.mustSwearTokenId = mustSwear;
    return { ...state, pendingChoice: enriched };
  },

  /* Если пират ушёл с неиспользованной клетки самолёта любым способом,
   * самолёт считается использованным и превращается в пустую клетку. */
  _consumeAirplaneOnLeave(state, origin, tokenId) {
    if (!origin || origin.onShipId != null || origin.x == null || origin.y == null) return state;
    const originCell = GameLogic.cellAt(state, origin.x, origin.y);
    if (!originCell || originCell.typeId !== 'airplane' || originCell.used) return state;
    const token = GameLogic.getTokenById(state, tokenId);
    if (!token) return state;
    const stillOnOrigin = !token.dead && token.onShipId == null && !token.inWater
      && token.x === origin.x && token.y === origin.y;
    if (stillOnOrigin) return state;
    return {
      ...state,
      cells: state.cells.map((cell) => (
        cell.x === origin.x && cell.y === origin.y
          ? {
            ...cell,
            typeId: 'empty-1',
            rotation: 0,
            faceUp: true,
            coins: 0,
            crowns: 0,
            lootInitialized: true,
            used: true,
            peeked: false,
          }
          : cell
      )),
    };
  },

  _resolveEntry(state, tokenId, x, y, ctx) {
    let token = GameLogic.getTokenById(state, tokenId);
    if (!token || token.dead) return { state, dead: true };
    /* Запоминаем клетку, с которой токен начал текущий переход: крокодил
     * возвращает именно на неё, а не в начало всей цепочки. */
    ctx.previous = {
      onShipId: token.onShipId,
      x: token.x,
      y: token.y,
      inWater: Boolean(token.inWater),
      stuck: token.stuck ? { ...token.stuck } : null,
    };
    if (isWaterCell(x, y)) {
      if (ctx.forced) {
        const ship = GameLogic.shipAt(state, x, y);
        if (ship) {
          if (GameLogic._isAllied(ship.ownerId, token.ownerId)) {
            const boarded = GameLogic._boardToken(state, tokenId, ship.id, ctx, { deliver: true });
            return { state: boarded.state, dead: boarded.dead };
          }
          ctx.significant = true;
          ctx.events.push(`${GameLogic.tokenName(token)} погиб от вражеского корабля`);
          return { state: GameLogic._killToken(state, tokenId), dead: true };
        }
      }
      return GameLogic._enterWater(state, tokenId, x, y, ctx);
    }
    const cell = GameLogic.cellAt(state, x, y);
    if (!cell) {
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} погиб за пределами поля`);
      return { state: GameLogic._killToken(state, tokenId), dead: true };
    }
    const key = `${x},${y}`;
    const isArrow = isArrowType(cell.typeId);
    if (ctx.visited.includes(key)) {
      if (isArrow) {
        let next = GameLogic._placeTokenOnCell(state, tokenId, x, y);
        const meet = GameLogic._resolveCharacterMeeting(next, `cell:${x},${y}`, ctx);
        return { state: meet.state, dead: false };
      }
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} погиб в цикле клеток`);
      return { state: GameLogic._killToken(state, tokenId), dead: true };
    }
    const wasClosed = !cell.faceUp;
    if (wasClosed && hasCargo(token) && !ctx.allowClosedCargo) {
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} погиб: с грузом нельзя открывать клетку`);
      return { state: GameLogic._killToken(state, tokenId), dead: true };
    }
    let next = GameLogic._placeTokenOnCell(state, tokenId, x, y);
    if (wasClosed) {
      if (ctx && Array.isArray(ctx.openedCells)) ctx.openedCells.push(cell.typeId);
      const before = GameLogic.getTokenById(next, tokenId);
      next = GameLogic.openCell(next, x, y, before.ownerId, tokenId);
      const after = GameLogic.getTokenById(next, tokenId);
      if (after && after.dead) {
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(before)} выпил ром и ушёл из игры`);
        return { state: next, dead: true };
      }
      if (before && isUntouchedPadre(before) && after && after.converted) {
        ctx.significant = true;
        ctx.events.push(`${GameLogic.tokenName(before)} превратился в пирата`);
      }
    }
    const combat = GameLogic._resolveCombatOnLand(next, tokenId, cell, ctx);
    next = combat.state;
    if (combat.dead) return { state: next, dead: true };
    if (ISLAND_CHARACTERS[cell.typeId]) {
      const already = next.tokens.some((candidate) => (
        candidate.kind === 'character' && candidate.characterId === cell.typeId
      ));
      if (!already) {
        const mover = GameLogic.getTokenById(next, tokenId);
        if (mover && !mover.dead) {
          next = GameLogic.joinCharacterAt(next, x, y, mover.ownerId);
          const owner = next.players.find((player) => player.id === mover.ownerId);
          ctx.significant = true;
          ctx.events.push(`${owner ? owner.name : ''}: к команде присоединился «${GameLogic.tokenName({ kind: 'character', characterId: cell.typeId })}»`.trim());
        }
      }
    }
    const meeting = GameLogic._resolveCharacterMeeting(next, `cell:${x},${y}`, ctx);
    next = meeting.state;
    const afterMeeting = GameLogic.getTokenById(next, tokenId);
    if (!afterMeeting || afterMeeting.dead) return { state: next, dead: true };
    return GameLogic._applyCellEffect(next, tokenId, cell, { wasClosed }, ctx);
  },

  resolveCellEntry(state, params = {}) {
    const tokenId = params.tokenId != null ? params.tokenId : state.selectedTokenId;
    const toX = params.toX;
    const toY = params.toY;
    const token = GameLogic.getTokenById(state, tokenId);
    if (!token) return { state, lastEvent: state.lastEvent, significant: false };
    const origin = params.origin || (token.onShipId != null
      ? { onShipId: token.onShipId, x: null, y: null, inWater: false }
      : { onShipId: null, x: token.x, y: token.y, inWater: Boolean(token.inWater) });
    const ctx = {
      visited: Array.isArray(params.visited) ? [...params.visited] : [],
      vector: params.direction || params.vector || null,
      origin,
      events: [],
      significant: false,
      newSkipIds: [],
      forced: true,
      shared: { mustSwearTokenId: null },
      openedCells: [],
    };
    const result = GameLogic._resolveEntry(state, tokenId, toX, toY, ctx);
    let next = GameLogic.recomputeGoldOnBoard(result.state);
    const lastEvent = ctx.events.length > 0 ? ctx.events.join('; ') : next.lastEvent;
    next = { ...next, lastEvent };
    GameLogic._registerHints(next, ctx);
    return { state: next, lastEvent, significant: ctx.significant };
  },

  _finalizeAction(state, ctx = {}) {
    let next = GameLogic.recomputeGoldOnBoard(state);
    const events = Array.isArray(ctx.events) ? [...ctx.events] : [];
    let significant = Boolean(ctx.significant);
    const activePlayer = next.players[next.activePlayerIndex];

    if (next.pendingChoice) {
      const eventText = events.length > 0 ? events.join('; ') : next.lastEvent;
      next = { ...next, lastEvent: eventText, notice: null, selectedTokenId: null, selectedShipId: null };
      return next;
    }
    const mustSwearTokenId = ctx.shared && ctx.shared.mustSwearTokenId != null
      ? ctx.shared.mustSwearTokenId
      : ctx.mustSwearTokenId;
    if (mustSwearTokenId != null) {
      const swearToken = GameLogic.getTokenById(next, mustSwearTokenId);
      if (swearToken && !swearToken.dead && swearToken.mustSwear) {
        return {
          ...next,
          lastEvent: events.length > 0 ? events.join('; ') : `${GameLogic.tokenName(swearToken)} должен выругаться`,
          notice: null,
          selectedTokenId: swearToken.id,
          selectedShipId: null,
        };
      }
    }

    const newSkipIds = new Set(Array.isArray(ctx.newSkipIds) ? ctx.newSkipIds : []);
    if (activePlayer) {
      for (const token of next.tokens) {
        if (token.dead || token.ownerId !== activePlayer.id) continue;
        if (token.mustSwear) {
          next = GameLogic._killToken(next, token.id);
          significant = true;
          events.push(`${GameLogic.tokenName(token)} не выругался и погиб`);
        }
      }
      next = {
        ...next,
        tokens: next.tokens.map((token) => (
          !token.dead && token.ownerId === activePlayer.id
            && token.skipTurn && !newSkipIds.has(token.id)
            ? { ...token, skipTurn: false }
            : token
        )),
      };
    }
    next = GameLogic.recomputeGoldOnBoard(next);
    if (activePlayer && !GameLogic.hasAliveTokens(next, activePlayer.id)) {
      events.push(`У игрока ${activePlayer.name} не осталось живых фигур`);
    }
    if (GameLogic._shouldGameOver(next)) {
      return {
        ...next,
        gameOver: true,
        pendingChoice: null,
        selectedTokenId: null,
        selectedShipId: null,
        notice: null,
        lastEvent: 'Партия окончена: всё золото доставлено',
      };
    }
    const fallback = ctx.fallbackEvent || (events.length > 0 ? events.join('; ') : next.lastEvent);
    const lastEvent = events.length > 0 ? events.join('; ') : fallback;
    if (next.mode && next.mode.developerMode) {
      return {
        ...next,
        activePlayerIndex: next.activePlayerIndex,
        moveNumber: next.moveNumber + 1,
        selectedTokenId: null,
        selectedShipId: null,
        pendingChoice: null,
        lastEvent,
        notice: significant ? lastEvent : null,
      };
    }
    return {
      ...next,
      activePlayerIndex: GameLogic.nextPlayerIndex(next),
      moveNumber: next.moveNumber + 1,
      selectedTokenId: null,
      selectedShipId: null,
      pendingChoice: null,
      lastEvent,
      notice: significant ? lastEvent : null,
    };
  },

  _shouldGameOver(state) {
    if (state.mode && state.mode.developerMode) return false;
    const allOpen = state.cells.every((cell) => cell.faceUp);
    if (!allOpen) return false;
    const recomputed = GameLogic.recomputeGoldOnBoard(state).goldOnBoard;
    return recomputed === 0;
  },

  _checkGameOver(state) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    if (!GameLogic._shouldGameOver(state)) return state;
    return {
      ...state,
      gameOver: true,
      pendingChoice: null,
      selectedTokenId: null,
      selectedShipId: null,
      notice: null,
      lastEvent: 'Партия окончена: всё золото доставлено',
    };
  },

  isResultsVisible(state) {
    return Boolean(state && state.gameOver);
  },

  shouldShowNotice(state) {
    if (!state || !state.notice) return false;
    return !GameLogic.isResultsVisible(state);
  },

  applyMove(state, toX, toY, options = {}) {
    const freeMove = Boolean(options && options.freeMove);
    if (!GameLogic.isMoveValid(state, toX, toY, options)) return state;
    let token = GameLogic.getTokenById(state, state.selectedTokenId);
    const movingPlayer = state.players[state.activePlayerIndex];
    const moveText = freeMove
      ? 'перемещён свободно'
      : (token.inWater ? 'проплыл по воде' : 'сошёл на берег');
    let origin;
    let vector;
    if (token.onShipId != null) {
      const ship = GameLogic.getShipById(state, token.onShipId);
      origin = { onShipId: ship.id, x: null, y: null, inWater: false };
      vector = { dx: toX - ship.x, dy: toY - ship.y };
    } else {
      origin = {
        onShipId: null,
        x: token.x,
        y: token.y,
        inWater: Boolean(token.inWater),
        stuck: token.stuck ? { ...token.stuck } : null,
      };
      vector = { dx: toX - token.x, dy: toY - token.y };
    }
    let baseState = state;
    if (freeMove) {
      baseState = GameLogic._updateToken(state, token.id, { stuck: null });
      token = GameLogic.getTokenById(baseState, token.id);
    }
    const ctx = {
      visited: [],
      vector,
      origin,
      events: [],
      significant: false,
      newSkipIds: [],
      forced: freeMove,
      allowClosedCargo: freeMove,
      shared: { mustSwearTokenId: null },
      previews: [],
      openedCells: [],
      fallbackEvent: movingPlayer
        ? `${movingPlayer.name}: «${GameLogic.tokenName(token)}» ${moveText}`
        : undefined,
    };
    const result = GameLogic._resolveEntry(baseState, token.id, toX, toY, ctx);
    const consumed = GameLogic._consumeAirplaneOnLeave(result.state, origin, token.id);
    const finalState = GameLogic._finalizeAction(consumed, ctx);
    GameLogic._registerPreviews(finalState, ctx);
    return GameLogic._registerHints(finalState, ctx);
  },

  isShipMoveValid(state, toX, toY) {
    if (!state || state.gameOver || state.pendingChoice) return false;
    if (!GameLogic.isSelectedShipValid(state)) return false;
    const ship = GameLogic.getShipById(state, state.selectedShipId);
    const movers = GameLogic.ownPiratesOnShip(state, ship.id)
      .filter((token) => !token.skipTurn && !token.mustSwear);
    if (movers.length === 0) return false;
    const side = GameLogic.FRAME_SIDES[ship.side];
    const currentIndex = GameLogic.sideIndexOf(ship);
    const targetIndex = side.positions.findIndex((position) => position.x === toX && position.y === toY);
    return targetIndex !== -1 && Math.abs(targetIndex - currentIndex) === 1;
  },

  applyShipMove(state, toX, toY) {
    if (!GameLogic.isShipMoveValid(state, toX, toY)) return state;
    const movingPlayer = state.players[state.activePlayerIndex];
    const movedShip = GameLogic.getShipById(state, state.selectedShipId);
    const horizontal = movedShip.side === 'north' || movedShip.side === 'south';
    const heading = horizontal
      ? (toX > movedShip.x ? 'east' : 'west')
      : (toY > movedShip.y ? 'south' : 'north');
    const direction = {
      east: 'на восток',
      west: 'на запад',
      south: 'на юг',
      north: 'на север',
    }[heading];
    let next = {
      ...state,
      ships: state.ships.map((ship) => (
        ship.id === state.selectedShipId ? { ...ship, x: toX, y: toY, heading } : ship
      )),
    };
    const swimmers = GameLogic.tokensAt(next, toX, toY).filter((token) => token.inWater);
    const ownSwimmers = swimmers.filter((token) => GameLogic._isAllied(token.ownerId, movedShip.ownerId));
    const enemySwimmers = swimmers.filter((token) => !GameLogic._isAllied(token.ownerId, movedShip.ownerId));
    const ctx = {
      visited: [],
      vector: null,
      origin: null,
      events: [],
      significant: false,
      newSkipIds: [],
    };
    const ownIds = new Set(ownSwimmers.map((token) => token.id));
    for (const token of ownSwimmers) {
      next = GameLogic._updateToken(next, token.id, {
        x: null,
        y: null,
        onShipId: movedShip.id,
        inWater: false,
        inCave: false,
        stuck: null,
      });
    }
    for (const token of enemySwimmers) {
      next = GameLogic._killToken(next, token.id);
      ctx.significant = true;
      ctx.events.push(`${GameLogic.tokenName(token)} погиб от столкновения с кораблём`);
    }
    const meeting = GameLogic._resolveCharacterMeeting(next, `ship:${movedShip.id}`, ctx);
    next = meeting.state;
    for (const token of ownSwimmers) {
      const current = GameLogic.getTokenById(next, token.id);
      if (!current || current.dead) continue;
      const value = tokenCargoValue(current);
      if (value > 0) {
        next = GameLogic._addStat(next, current.ownerId, 'gold', value);
        next = GameLogic._updateToken(next, token.id, { cargo: [] });
      }
    }
    let lastEvent = `${movingPlayer.name}: корабль переместился ${direction}`;
    if (ownIds.size > 0) {
      const names = ownSwimmers.map((token) => `«${GameLogic.tokenName(token)}»`).join(', ');
      lastEvent += `; на борт поднят ${names}`;
    }
    if (enemySwimmers.length > 0) {
      lastEvent += `; вражеский пират погиб (${enemySwimmers.length})`;
    }
    const ctxForFinish = {
      ...ctx,
      events: ctx.events.length > 0 ? ctx.events : [lastEvent],
      significant: ctx.significant,
      fallbackEvent: lastEvent,
    };
    return GameLogic._finalizeAction(next, ctxForFinish);
  },

  isReturnValid(state, shipId) {
    if (!state || state.gameOver || state.pendingChoice) return false;
    if (!GameLogic.isSelectedTokenValid(state)) return false;
    const token = GameLogic.getTokenById(state, state.selectedTokenId);
    if (!token || token.dead || token.skipTurn || token.mustSwear || token.inCave) return false;
    if (token.onShipId != null) return false;
    if (token.stuck != null) {
      if (token.stuck.type === 'pitfall') return false;
      if (token.stuck.type === 'rotate') {
        const cell = token.x != null ? GameLogic.cellAt(state, token.x, token.y) : null;
        const total = cell ? GameLogic.cellFaceCount(cell) : null;
        if (total == null || token.stuck.step < total) return false;
      }
    }
    const ship = GameLogic.getShipById(state, shipId);
    if (!ship || !GameLogic._isAllied(ship.ownerId, token.ownerId)) return false;
    if (token.inWater) {
      if (token.x == null || token.y == null) return false;
      if (ship.x === token.x && ship.y === token.y) return true;
      return GameLogic.waterNeighbors(token.x, token.y)
        .some((neighbor) => neighbor.x === ship.x && neighbor.y === ship.y);
    }
    if (token.x == null || token.y == null) return false;
    return GameLogic.returnCells(ship)
      .some((cell) => cell.x === token.x && cell.y === token.y);
  },

  applyReturn(state, shipId) {
    if (!GameLogic.isReturnValid(state, shipId)) return state;
    const movingPlayer = state.players[state.activePlayerIndex];
    const returnedToken = GameLogic.getTokenById(state, state.selectedTokenId);
    const ctx = {
      visited: [],
      vector: null,
      origin: null,
      events: [],
      significant: false,
      newSkipIds: [],
    };
    const boarded = GameLogic._boardToken(state, returnedToken.id, shipId, ctx, { deliver: true });
    let next = boarded.state;
    const meeting = GameLogic._resolveCharacterMeeting(next, `ship:${shipId}`, ctx);
    next = meeting.state;
    const after = GameLogic.getTokenById(next, returnedToken.id);
    if (after && !after.dead) {
      const value = tokenCargoValue(after);
      if (value > 0) {
        next = GameLogic._addStat(next, after.ownerId, 'gold', value);
        next = GameLogic._updateToken(next, returnedToken.id, { cargo: [] });
      }
    }
    next = GameLogic._consumeAirplaneOnLeave(
      next,
      returnedToken.x != null && returnedToken.y != null
        ? { onShipId: null, x: returnedToken.x, y: returnedToken.y }
        : null,
      returnedToken.id,
    );
    const event = `${movingPlayer.name}: «${GameLogic.tokenName(returnedToken)}» вернулся на корабль`;
    return GameLogic._finalizeAction(next, {
      ...ctx,
      events: ctx.events.length > 0 ? ctx.events : [event],
      significant: ctx.significant,
      fallbackEvent: event,
    });
  },

  _pendingContext(pending, token) {
    return {
      visited: [],
      vector: null,
      origin: pending.chain && pending.chain.origin
        ? { ...pending.chain.origin }
        : { onShipId: null, x: token.x, y: token.y, inWater: Boolean(token.inWater) },
      events: Array.isArray(pending.events) ? [...pending.events] : [],
      significant: Boolean(pending.significant),
      newSkipIds: Array.isArray(pending.newSkipIds) ? [...pending.newSkipIds] : [],
      forced: true,
      allowClosedCargo: false,
      shared: {
        mustSwearTokenId: pending.mustSwearTokenId != null ? pending.mustSwearTokenId : null,
      },
      previews: [],
      openedCells: [],
    };
  },

  applyPendingChoice(state, x, y) {
    if (!state || state.gameOver || !state.pendingChoice) return state;
    const pending = state.pendingChoice;
    const option = pending.options.find((candidate) => candidate.x === x && candidate.y === y);
    if (!option) return state;
    const token = GameLogic.getTokenById(state, pending.tokenId);
    if (!token || token.dead) return { ...state, pendingChoice: null };
    const baseCtx = GameLogic._pendingContext(pending, token);
    if (pending.kind === 'cave' || pending.kind === 'airplane'
      || pending.kind === 'arrow' || pending.kind === 'horse') {
      const candidate = pending.candidate;
      if (!candidate || candidate.x !== x || candidate.y !== y) {
        return {
          ...state,
          pendingChoice: { ...pending, candidate: { x, y } },
        };
      }
    }
    if (pending.kind === 'lighthouse') {
      if (pending.awaitingContinue) return state;
      if (pending.selected.some((cell) => cell.x === x && cell.y === y)) return state;
      const candidate = pending.candidate;
      if (!candidate || candidate.x !== x || candidate.y !== y) {
        return {
          ...state,
          pendingChoice: { ...pending, candidate: { x, y } },
        };
      }
      const selected = [...pending.selected, { x, y }];
      const total = Math.min(4, pending.options.length);
      const cells = state.cells.map((cell) => (
        cell.x === x && cell.y === y ? { ...cell, peeked: true } : cell
      ));
      return {
        ...state,
        cells,
        pendingChoice: {
          ...pending,
          selected,
          picked: { x, y },
          candidate: null,
          awaitingContinue: selected.length >= total,
        },
      };
    }
    if (pending.kind === 'earthquake') {
      if (pending.selected.some((cell) => cell.x === x && cell.y === y)) return state;
      const candidate = pending.candidate;
      if (!candidate || candidate.x !== x || candidate.y !== y) {
        return {
          ...state,
          pendingChoice: { ...pending, candidate: { x, y } },
        };
      }
      if (pending.selected.length === 0) {
        return {
          ...state,
          pendingChoice: {
            ...pending,
            selected: [{ x, y }],
            picked: { x, y },
            candidate: null,
          },
        };
      }
      const first = pending.selected[0];
      const a = GameLogic.cellAt(state, first.x, first.y);
      const b = GameLogic.cellAt(state, x, y);
      if (!a || !b) return state;
      const swapped = {
        typeId: b.typeId,
        rotation: b.rotation,
        faceUp: b.faceUp,
        peeked: b.peeked,
        coins: b.coins,
        crowns: b.crowns,
        lootInitialized: b.lootInitialized,
        used: b.used,
      };
      const swappedB = {
        typeId: a.typeId,
        rotation: a.rotation,
        faceUp: a.faceUp,
        peeked: a.peeked,
        coins: a.coins,
        crowns: a.crowns,
        lootInitialized: a.lootInitialized,
        used: a.used,
      };
      let next = {
        ...state,
        cells: state.cells.map((cell) => {
          if (cell.x === first.x && cell.y === first.y) return { ...cell, ...swapped };
          if (cell.x === x && cell.y === y) return { ...cell, ...swappedB };
          return cell;
        }),
        pendingChoice: null,
      };
      baseCtx.significant = true;
      baseCtx.events.push(`${state.players[state.activePlayerIndex].name}: землетрясение поменяло клетки местами`);
      return GameLogic._finalizeAction(next, baseCtx);
    }
    if (pending.kind === 'cave') {
      GameLogic._recordPreview({ ...state, pendingChoice: null }, baseCtx);
      let next = {
        ...state,
        pendingChoice: null,
        tokens: state.tokens.map((candidate) => (
          candidate.id === token.id
            ? { ...candidate, x, y, inCave: false, onShipId: null, inWater: false }
            : candidate
        )),
      };
      const meet = GameLogic._resolveCharacterMeeting(next, `cell:${x},${y}`, baseCtx);
      next = meet.state;
      const finalState = GameLogic._finalizeAction(next, {
        ...baseCtx,
        fallbackEvent: `${state.players[state.activePlayerIndex].name}: «${GameLogic.tokenName(token)}» прошёл через пещеру`,
      });
      GameLogic._registerPreviews(finalState, baseCtx);
      return GameLogic._registerHints(finalState, baseCtx);
    }
    if (pending.kind === 'airplane') {
      const origin = { x: token.x, y: token.y };
      let next = {
        ...state,
        pendingChoice: null,
        cells: state.cells.map((cell) => (
          cell.x === origin.x && cell.y === origin.y
            ? {
              ...cell,
              typeId: 'empty-1',
              rotation: 0,
              faceUp: true,
              coins: 0,
              crowns: 0,
              lootInitialized: true,
              used: true,
              peeked: false,
            }
            : cell
        )),
      };
      const flightEvent = `${state.players[state.activePlayerIndex].name}: самолёт перенёс «${GameLogic.tokenName(token)}»`;
      const ctx = {
        ...baseCtx,
        origin: { onShipId: null, x: origin.x, y: origin.y, inWater: false },
        events: [...baseCtx.events, flightEvent],
        significant: true,
        allowClosedCargo: true,
        forced: true,
      };
      const result = GameLogic._resolveEntry(next, token.id, x, y, ctx);
      const finalState = GameLogic._finalizeAction(result.state, ctx);
      GameLogic._registerPreviews(finalState, ctx);
      return GameLogic._registerHints(finalState, ctx);
    }
    if (pending.kind === 'arrow') {
      const visited = pending.chain && Array.isArray(pending.chain.visited) ? [...pending.chain.visited] : [];
      const vector = { dx: Math.sign(x - token.x), dy: Math.sign(y - token.y) };
      const ctx = { ...baseCtx, visited, vector, forced: true };
      GameLogic._recordPreview({ ...state, pendingChoice: null }, ctx);
      const result = GameLogic._resolveEntry({ ...state, pendingChoice: null }, token.id, x, y, ctx);
      const finalState = GameLogic._finalizeAction(result.state, ctx);
      GameLogic._registerPreviews(finalState, ctx);
      return GameLogic._registerHints(finalState, ctx);
    }
    if (pending.kind === 'horse') {
      const visited = pending.chain && Array.isArray(pending.chain.visited) ? [...pending.chain.visited] : [];
      const vector = { dx: x - token.x, dy: y - token.y };
      const ctx = { ...baseCtx, visited, vector, forced: true };
      GameLogic._recordPreview({ ...state, pendingChoice: null }, ctx);
      const result = GameLogic._resolveEntry({ ...state, pendingChoice: null }, token.id, x, y, ctx);
      const finalState = GameLogic._finalizeAction(result.state, ctx);
      GameLogic._registerPreviews(finalState, ctx);
      return GameLogic._registerHints(finalState, ctx);
    }
    return state;
  },

  continuePendingChoice(state) {
    if (!state || state.gameOver || !state.pendingChoice) return state;
    const pending = state.pendingChoice;
    if (pending.kind !== 'lighthouse' || !pending.awaitingContinue) return state;
    const token = GameLogic.getTokenById(state, pending.tokenId);
    if (!token || token.dead) return { ...state, pendingChoice: null };
    const next = { ...state, pendingChoice: null };
    return GameLogic._finalizeAction(next, {
      ...GameLogic._pendingContext(pending, token),
      fallbackEvent: state.lastEvent,
    });
  },

  swear(state, tokenId = state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return state;
    if (!token.mustSwear) return state;
    const next = GameLogic._updateToken(state, token.id, { mustSwear: false });
    return GameLogic._finalizeAction(next, {
      events: [`${activePlayer.name}: «${GameLogic.tokenName(token)}» выругался`],
      significant: true,
    });
  },

  advance(state, tokenId = state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    const token = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!token || token.dead || !activePlayer || token.ownerId !== activePlayer.id) return state;
    if (token.skipTurn || token.mustSwear || token.inCave || token.inWater || token.onShipId != null) return state;
    if (!token.stuck || token.stuck.type !== 'rotate') return state;
    const cell = token.x != null ? GameLogic.cellAt(state, token.x, token.y) : null;
    const total = cell ? GameLogic.cellFaceCount(cell) : null;
    if (!cell || total == null || token.stuck.step >= total) return state;
    const nextStep = token.stuck.step + 1;
    const enemies = GameLogic._enemyTokensAt(state, token.x, token.y, token)
      .filter((enemy) => GameLogic._rotateStepOf(enemy) === nextStep);
    let next = state;
    let significant = false;
    const events = [];
    if (enemies.length > 0) {
      if (!GameLogic.isPirateToken(token) || hasCargo(token)) return state;
      let knocked = 0;
      for (const enemy of enemies) {
        if (isTuzemets(enemy)) {
          next = GameLogic._captureTuzemets(next, enemy.id, token.ownerId);
          significant = true;
          events.push(`${GameLogic.tokenName(token)} захватил Туземца`);
        } else if (GameLogic.isPirateToken(enemy)) {
          next = GameLogic._knockOutToken(next, enemy.id, cell);
          knocked += 1;
        }
      }
      if (knocked > 0) {
        significant = true;
        events.push(`${GameLogic.tokenName(token)} побил врагов (${knocked})`);
      }
    }
    next = GameLogic._updateToken(next, token.id, { stuck: { type: 'rotate', step: nextStep } });
    return GameLogic._finalizeAction(next, {
      events,
      significant,
      fallbackEvent: `${activePlayer.name}: «${GameLogic.tokenName(token)}» продвинулся по вертушке`,
    });
  },

  getRevivablePirates(state, tokenId = state.selectedTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return [];
    const reviver = GameLogic.getTokenById(state, tokenId);
    const activePlayer = state.players[state.activePlayerIndex];
    if (!reviver || reviver.dead || !activePlayer || reviver.ownerId !== activePlayer.id) return [];
    if (reviver.inWater || reviver.onShipId != null || reviver.inCave || reviver.skipTurn || reviver.mustSwear) return [];
    if (reviver.x == null || reviver.y == null) return [];
    const cell = GameLogic.cellAt(state, reviver.x, reviver.y);
    if (!cell || !cell.faceUp || cell.typeId !== 'fort-aborigine') return [];
    const canRevive = (reviver.kind === 'pirate')
      || (reviver.kind === 'character' && reviver.characterId === 'padre' && reviver.converted);
    if (!canRevive) return [];
    const deadPirates = state.tokens
      .filter((token) => token.ownerId === activePlayer.id && token.kind === 'pirate' && token.dead)
      .sort((a, b) => a.num - b.num);
    if (deadPirates.length === 0) return [];
    const aliveStarter = state.tokens.filter((token) => (
      token.ownerId === activePlayer.id && token.kind === 'pirate' && !token.dead
    )).length;
    if (aliveStarter >= 3) return [];
    const fighters = state.tokens.filter((token) => (
      token.ownerId === activePlayer.id && GameLogic.isPirateToken(token)
    )).length;
    if (fighters >= 3) return [];
    return deadPirates;
  },

  revivePirate(state, deadTokenId) {
    if (!state || state.gameOver || state.pendingChoice) return state;
    const revivable = GameLogic.getRevivablePirates(state);
    const deadToken = revivable.find((token) => token.id === deadTokenId);
    if (!deadToken) return state;
    const reviver = GameLogic.getTokenById(state, state.selectedTokenId);
    if (!reviver) return state;
    let next = GameLogic._updateToken(state, deadToken.id, {
      dead: false,
      x: reviver.x,
      y: reviver.y,
      onShipId: null,
      cargo: [],
      inWater: false,
      stuck: null,
      skipTurn: false,
      mustSwear: false,
      inCave: false,
      converted: false,
    });
    const activePlayer = next.players[next.activePlayerIndex];
    const event = `${activePlayer.name}: воскрешён пират «${GameLogic.tokenName(deadToken)}»`;
    next = GameLogic.recomputeGoldOnBoard(next);
    return GameLogic._finalizeAction(next, {
      events: [event],
      significant: true,
      fallbackEvent: event,
    });
  },

  getWinner(state) {
    if (!state || !Array.isArray(state.players) || state.players.length === 0) return null;
    let maxGold = -1;
    let winners = [];
    for (const player of state.players) {
      const gold = state.stats[player.id] ? state.stats[player.id].gold : 0;
      if (gold > maxGold) {
        maxGold = gold;
        winners = [player.id];
      } else if (gold === maxGold) {
        winners.push(player.id);
      }
    }
    return winners.length === 1 ? winners[0] : null;
  },

  getResults(state) {
    const players = state.players.map((player) => ({
      id: player.id,
      name: player.name,
      gold: state.stats[player.id] ? state.stats[player.id].gold : 0,
    }));
    const winnerId = GameLogic.getWinner(state);
    const maxGold = players.reduce((max, player) => Math.max(max, player.gold), 0);
    const draw = winnerId === null && players.filter((player) => player.gold === maxGold).length > 1;
    return {
      gameOver: Boolean(state.gameOver),
      players,
      winnerId,
      draw,
      maxGold,
    };
  },

  peekCell(state, x, y) {
    const cell = GameLogic.cellAt(state, x, y);
    if (!cell) return null;
    const type = GameLogic.getCellType(cell.typeId);
    const base = {
      x: cell.x,
      y: cell.y,
      typeId: cell.typeId,
      rotation: cell.rotation,
      type,
      used: Boolean(cell.used),
    };
    if (cell.faceUp) {
      return {
        ...base,
        faceUp: true,
        peeked: false,
        coins: cell.coins,
        crowns: cell.crowns,
        lootInitialized: cell.lootInitialized,
      };
    }
    const loot = GameLogic.lootForCellType(cell.typeId);
    return {
      ...base,
      faceUp: false,
      peeked: true,
      coins: loot.coins,
      crowns: loot.crowns,
      lootInitialized: false,
      rum: GameLogic.rumForCellType(cell.typeId),
    };
  },

  dismissNotice(state) {
    if (!state || !state.notice) return state;
    return { ...state, notice: null };
  },

  createSaveData(state) {
    return {
      version: SAVE_VERSION,
      mode: { ...state.mode },
      state: {
        ...state,
        selectedTokenId: null,
        selectedShipId: null,
        notice: null,
      },
    };
  },

  restoreSaveData(data) {
    if (!data || typeof data !== 'object') return null;
    if (data.version !== SAVE_VERSION) return null;
    const saved = data.state;
    const mode = data.mode;
    if (!saved || typeof saved !== 'object' || !mode || typeof mode !== 'object') return null;
    const { playerCount, developerMode } = mode;
    if (!Number.isInteger(playerCount) || playerCount < 1 || playerCount > 4) return null;
    if (developerMode && playerCount !== 1) return null;
    if (!developerMode && playerCount < 2) return null;
    const sides = PLAYER_SIDES_BY_COUNT[playerCount];
    if (!sides) return null;
    const {
      players, ships, tokens, cells, activePlayerIndex, stats,
      moveNumber, lastEvent, goldOnBoard,
    } = saved;
    if (!Array.isArray(players) || players.length !== playerCount) return null;
    if (!Array.isArray(ships) || ships.length !== playerCount) return null;
    const characterLimit = Object.keys(ISLAND_CHARACTERS).length;
    if (!Array.isArray(tokens)
      || tokens.length < playerCount * TOKENS_PER_PLAYER
      || tokens.length > (playerCount * TOKENS_PER_PLAYER) + characterLimit) return null;
    if (!Array.isArray(cells) || cells.length !== LAND_CELL_COUNT) return null;
    if (!Number.isInteger(activePlayerIndex) || activePlayerIndex < 0 || activePlayerIndex >= playerCount) return null;
    if (!Array.isArray(stats) || stats.length !== playerCount) return null;
    if (!Number.isInteger(moveNumber) || moveNumber < 1) return null;
    if (typeof lastEvent !== 'string') return null;
    if (typeof goldOnBoard !== 'number' || !Number.isFinite(goldOnBoard)) return null;
    if (typeof saved.gameOver !== 'boolean') return null;
    const validTypes = new Set(CELL_TYPES.map((type) => type.id));
    const cellKeys = new Set();
    for (const cell of cells) {
      if (!cell || !Number.isInteger(cell.x) || !Number.isInteger(cell.y)) return null;
      if (!GameLogic.isCellInBounds(null, cell.x, cell.y)) return null;
      if (typeof cell.typeId !== 'string' || !validTypes.has(cell.typeId)) return null;
      if (typeof cell.faceUp !== 'boolean') return null;
      if (!Number.isInteger(cell.rotation) || cell.rotation < 0 || cell.rotation > 3) return null;
      if (!GameLogic.isRotatableArrow(cell.typeId) && cell.rotation !== 0) return null;
      if (!Number.isInteger(cell.coins) || cell.coins < 0) return null;
      if (!Number.isInteger(cell.crowns) || cell.crowns < 0) return null;
      if (typeof cell.lootInitialized !== 'boolean') return null;
      if (typeof cell.used !== 'boolean') return null;
      if ('peeked' in cell && typeof cell.peeked !== 'boolean') return null;
      const peeked = 'peeked' in cell ? cell.peeked : false;
      if (cell.faceUp && peeked) return null;
      if (!cell.faceUp && (cell.coins !== 0 || cell.crowns !== 0 || cell.lootInitialized)) return null;
      if (peeked && (cell.coins !== 0 || cell.crowns !== 0 || cell.lootInitialized)) return null;
      const key = `${cell.x},${cell.y}`;
      if (cellKeys.has(key)) return null;
      cellKeys.add(key);
    }
    for (let i = 0; i < playerCount; i += 1) {
      const player = players[i];
      if (!player || player.id !== i || typeof player.name !== 'string' || typeof player.color !== 'string') return null;
      const playerStats = stats[i];
      if (!playerStats || typeof playerStats.gold !== 'number' || typeof playerStats.rum !== 'number') return null;
      if (!Number.isFinite(playerStats.gold) || !Number.isFinite(playerStats.rum)) return null;
    }
    const normalizedShips = [];
    for (let i = 0; i < playerCount; i += 1) {
      const ship = ships[i];
      if (!ship || ship.id !== i || ship.ownerId !== i) return null;
      if (!sides.includes(ship.side)) return null;
      const onSide = FRAME_SIDES[ship.side].positions
        .some((position) => position.x === ship.x && position.y === ship.y);
      if (!onSide) return null;
      const horizontal = ship.side === 'north' || ship.side === 'south';
      const allowedHeadings = horizontal ? ['east', 'west'] : ['north', 'south'];
      const heading = ship.heading == null
        ? GameLogic.defaultShipHeading(ship.side)
        : ship.heading;
      if (!allowedHeadings.includes(heading)) return null;
      normalizedShips.push({ ...ship, heading });
    }
    const tokenIds = new Set();
    const characterIds = new Set();
    const pirateNumsByOwner = new Map();
    const crewNumsByOwner = new Map();
    const claimCrewNum = (ownerId, num) => {
      if (!crewNumsByOwner.has(ownerId)) crewNumsByOwner.set(ownerId, new Set());
      const nums = crewNumsByOwner.get(ownerId);
      if (nums.has(num)) return false;
      nums.add(num);
      return true;
    };
    for (const token of tokens) {
      if (!token || !Number.isInteger(token.id) || tokenIds.has(token.id)) return null;
      tokenIds.add(token.id);
      if (!Number.isInteger(token.ownerId) || token.ownerId < 0 || token.ownerId >= playerCount) return null;
      if (typeof token.dead !== 'boolean') return null;
      if (typeof token.inWater !== 'boolean') return null;
      if (!isValidStuckState(token.stuck)) return null;
      if (typeof token.skipTurn !== 'boolean') return null;
      if (typeof token.mustSwear !== 'boolean') return null;
      if (typeof token.inCave !== 'boolean') return null;
      if (typeof token.converted !== 'boolean') return null;
      if (!Array.isArray(token.cargo) && token.cargo !== null) return null;
      if (token.kind === 'pirate') {
        if (token.characterId !== null) return null;
        if (!Number.isInteger(token.num) || token.num < 1 || token.num > TOKENS_PER_PLAYER) return null;
        if (!pirateNumsByOwner.has(token.ownerId)) pirateNumsByOwner.set(token.ownerId, new Set());
        const nums = pirateNumsByOwner.get(token.ownerId);
        if (nums.has(token.num)) return null;
        nums.add(token.num);
        if (!claimCrewNum(token.ownerId, token.num)) return null;
        if (token.converted) return null;
      } else if (token.kind === 'character') {
        if (token.num !== null) {
          if (!Number.isInteger(token.num) || token.num < 1) return null;
          if (!claimCrewNum(token.ownerId, token.num)) return null;
        }
        if (typeof token.characterId !== 'string' || !ISLAND_CHARACTERS[token.characterId]) return null;
        if (characterIds.has(token.characterId)) return null;
        characterIds.add(token.characterId);
        if (token.converted && (token.characterId !== 'padre' || token.dead)) return null;
      } else {
        return null;
      }
      if (token.dead) {
        if (token.inWater !== false || token.stuck !== null || token.skipTurn !== false
          || token.mustSwear !== false || token.inCave !== false || token.converted !== false) return null;
        if (token.x !== null || token.y !== null || token.onShipId !== null || token.cargo !== null) return null;
      } else {
        if (!Array.isArray(token.cargo)) return null;
        if (token.cargo.some((item) => item !== 'coin' && item !== 'crown')) return null;
        if (token.kind === 'character' && token.characterId === 'tuzemets') {
          if (token.cargo.length > 2 || token.cargo.some((item) => item !== 'coin')) return null;
        } else if (isUntouchedPadre(token)) {
          if (token.cargo.length !== 0) return null;
        } else if (token.cargo.length > 1) {
          return null;
        }
        if (token.inWater) {
          if (token.onShipId !== null || token.inCave || token.stuck !== null) return null;
          if (!Number.isInteger(token.x) || !Number.isInteger(token.y)) return null;
          if (!GameLogic.isWaterCell(token.x, token.y)) return null;
        } else if (token.inCave) {
          if (token.onShipId !== null) return null;
          if (!Number.isInteger(token.x) || !Number.isInteger(token.y)) return null;
          const cell = GameLogic.cellAt({ cells }, token.x, token.y);
          if (!cell || cell.typeId !== 'cave' || !cell.faceUp) return null;
        } else if (token.onShipId === null) {
          if (!Number.isInteger(token.x) || !Number.isInteger(token.y)) return null;
          if (!GameLogic.isCellInBounds(null, token.x, token.y)) return null;
        } else {
          if (!Number.isInteger(token.onShipId) || token.onShipId !== token.ownerId) return null;
          if (token.x !== null || token.y !== null) return null;
        }
      }
    }
    for (let ownerId = 0; ownerId < playerCount; ownerId += 1) {
      const nums = pirateNumsByOwner.get(ownerId);
      if (!nums || nums.size !== TOKENS_PER_PLAYER) return null;
      for (let num = 1; num <= TOKENS_PER_PLAYER; num += 1) {
        if (!nums.has(num)) return null;
      }
    }
    let pendingChoice = null;
    if (!('pendingChoice' in saved) || saved.pendingChoice === undefined) return null;
    if (saved.pendingChoice != null) {
      if (saved.gameOver) return null;
      const pending = saved.pendingChoice;
      if (typeof pending !== 'object' || Array.isArray(pending)) return null;
      if (!Number.isInteger(pending.tokenId)) return null;
      const pendingToken = tokens.find((token) => token.id === pending.tokenId);
      if (!pendingToken || pendingToken.dead) return null;
      if (!['arrow', 'horse', 'airplane', 'lighthouse', 'cave', 'earthquake'].includes(pending.kind)) return null;
      if (!Array.isArray(pending.options) || pending.options.length === 0) return null;
      const optionKeys = new Set();
      for (const option of pending.options) {
        if (!option || !Number.isInteger(option.x) || !Number.isInteger(option.y)) return null;
        if (!GameLogic.isWaterCell(option.x, option.y)
          && !GameLogic.isCellInBounds(null, option.x, option.y)) return null;
        const key = `${option.x},${option.y}`;
        if (optionKeys.has(key)) return null;
        optionKeys.add(key);
      }
      if (pending.picked != null) {
        if (!Number.isInteger(pending.picked.x) || !Number.isInteger(pending.picked.y)) return null;
        if (!optionKeys.has(`${pending.picked.x},${pending.picked.y}`)) return null;
      }
      if (!Array.isArray(pending.selected)) return null;
      if (pending.kind !== 'lighthouse' && pending.kind !== 'earthquake' && pending.selected.length > 0) return null;
      const selectedKeys = new Set();
      for (const cell of pending.selected) {
        if (!cell || !Number.isInteger(cell.x) || !Number.isInteger(cell.y)) return null;
        const key = `${cell.x},${cell.y}`;
        if (!optionKeys.has(key) || selectedKeys.has(key)) return null;
        selectedKeys.add(key);
      }
      if (pending.kind === 'lighthouse' && pending.selected.length > 4) return null;
      if (pending.kind === 'earthquake' && pending.selected.length > 1) return null;
      if (pending.candidate != null) {
        if (!Number.isInteger(pending.candidate.x) || !Number.isInteger(pending.candidate.y)) return null;
        const candidateKey = `${pending.candidate.x},${pending.candidate.y}`;
        if (!optionKeys.has(candidateKey) || selectedKeys.has(candidateKey)) return null;
      }
      if ('awaitingContinue' in pending && typeof pending.awaitingContinue !== 'boolean') return null;
      if (pending.awaitingContinue && pending.kind !== 'lighthouse') return null;
      let awaitingContinue = false;
      if (pending.kind === 'lighthouse') {
        const total = Math.min(4, pending.options.length);
        awaitingContinue = pending.awaitingContinue === true;
        if (awaitingContinue) {
          if (pending.selected.length !== total || pending.candidate != null) return null;
        } else if (pending.selected.length >= total) {
          return null;
        }
      }
      pendingChoice = {
        ...pending,
        options: pending.options.map((option) => ({ ...option })),
        picked: pending.picked ? { ...pending.picked } : null,
        selected: pending.selected.map((cell) => ({ ...cell })),
        candidate: pending.candidate ? { ...pending.candidate } : null,
      };
      if (pending.kind === 'lighthouse') pendingChoice.awaitingContinue = awaitingContinue;
      else delete pendingChoice.awaitingContinue;
    }
    /* Старые сохранения хранят персонажей без номера: выдаём им следующие
     * свободные номера в команде, чтобы на поле был нумерованный кружок. */
    const crewNums = new Map();
    for (const token of tokens) {
      if (!Number.isInteger(token.num)) continue;
      if (!crewNums.has(token.ownerId)) crewNums.set(token.ownerId, new Set());
      crewNums.get(token.ownerId).add(token.num);
    }
    const normalizedTokens = tokens.map((token) => {
      let num = token.num;
      if (token.kind === 'character' && num === null) {
        if (!crewNums.has(token.ownerId)) crewNums.set(token.ownerId, new Set());
        const used = crewNums.get(token.ownerId);
        num = TOKENS_PER_PLAYER + 1;
        while (used.has(num)) num += 1;
        used.add(num);
      }
      return {
        ...token,
        num,
        cargo: Array.isArray(token.cargo) ? [...token.cargo] : null,
      };
    });
    let seenHintTypes = [];
    if ('seenHintTypes' in saved) {
      if (!Array.isArray(saved.seenHintTypes)
        || saved.seenHintTypes.some((typeId) => typeof typeId !== 'string')) return null;
      seenHintTypes = [...new Set(saved.seenHintTypes.filter((typeId) => validTypes.has(typeId)))];
    }
    const normalized = GameLogic.recomputeGoldOnBoard({
      ...saved,
      seenHintTypes,
      players: players.map((player) => ({ ...player })),
      mode: { playerCount, developerMode: Boolean(developerMode) },
      ships: normalizedShips,
      tokens: normalizedTokens,
      cells: cells.map((cell) => ({ ...cell, peeked: Boolean(cell.peeked) })),
      stats: stats.map((playerStats) => ({ ...playerStats })),
      pendingChoice,
      selectedTokenId: null,
      selectedShipId: null,
      notice: null,
    });
    const expectedGameOver = !developerMode
      && normalized.cells.every((cell) => cell.faceUp)
      && normalized.goldOnBoard === 0;
    if (saved.gameOver !== expectedGameOver) return null;
    normalized.gameOver = expectedGameOver;
    return normalized;
  },
};

/* ===== Ассеты ===== */

const ASSETS = {
  boardMap: 'assets/board/board-map.png',
  sea: 'assets/board/sea.png',
  ship: 'assets/board/ship.png',
  goldIcon: 'assets/icons/gold.png',
  cell(art) {
    return `assets/cells/${art}.png`;
  },
  portrait(ownerId, num) {
    return `assets/portraits/team-${ownerId + 1}/member-${num}.png`;
  },
  characterPortrait(characterId) {
    return `assets/portraits/characters/${characterId}.png`;
  },
};

/* Большая карта поля: одна картинка разрезается по клеткам.
 * Позиция фрагмента у каждой клетки задаётся переменными --map-x/--map-y.
 * Если картинка отсутствует, остаётся монотонная палитровая заливка. */
function loadBoardMap() {
  const image = new Image();
  image.src = ASSETS.boardMap;
  image.addEventListener('load', () => {
    document.documentElement.style.setProperty('--board-map-image', `url("${ASSETS.boardMap}")`);
  });
  return image;
}

/* Картинки лиц клеток подгружаются по требованию и кэшируются по art.
 * Пока файл не найден, открытая клетка показывает заглушку. */
const cellArtStatus = new Map();

function ensureCellArt(art, onChange) {
  if (cellArtStatus.has(art)) return cellArtStatus.get(art);
  cellArtStatus.set(art, null);
  const image = new Image();
  image.addEventListener('load', () => {
    cellArtStatus.set(art, true);
    if (onChange) onChange();
  });
  image.addEventListener('error', () => {
    cellArtStatus.set(art, false);
    if (onChange) onChange();
  });
  image.src = ASSETS.cell(art);
  return null;
}

/* Текстуры моря и корабля: включают CSS-слой только если файл доступен,
 * иначе остаются палитровые заглушки. */
function loadTextureFlag(src, className) {
  const image = new Image();
  image.addEventListener('load', () => document.documentElement.classList.add(className));
  image.src = src;
}

/* Сохранение локальной партии в браузерном хранилище. Если хранилище
 * недоступно, игра продолжает работать без сохранения. */
function loadSavedGame() {
  try {
    for (const legacyKey of GameLogic.LEGACY_SAVE_STORAGE_KEYS) {
      window.localStorage.removeItem(legacyKey);
    }
    const raw = window.localStorage.getItem(GameLogic.SAVE_STORAGE_KEY);
    if (!raw) return null;
    const state = GameLogic.restoreSaveData(JSON.parse(raw));
    if (!state) {
      window.localStorage.removeItem(GameLogic.SAVE_STORAGE_KEY);
      return null;
    }
    return state;
  } catch (error) {
    return null;
  }
}

function saveGame(state) {
  try {
    const data = GameLogic.createSaveData(state);
    window.localStorage.setItem(GameLogic.SAVE_STORAGE_KEY, JSON.stringify(data));
  } catch (error) {
    // Хранилище недоступно или переполнено — играем без сохранения.
  }
}

function clearSavedGame() {
  GameLogic.clearPartySaveFromStorage(window.localStorage);
}

function loadSettings() {
  return GameLogic.loadSettingsFromStorage(window.localStorage);
}

function saveSettings(settings) {
  return GameLogic.saveSettingsToStorage(window.localStorage, settings);
}

/* Статичные слоты: один — центр, два — вровень, три — пирамидкой.
 * Порядок токенов в стопке не зависит от выбора. */
/* Слоты для аватаров в контейнере: группа всегда центрирована. */
const AVATAR_SLOTS = {
  1: [{ x: 0, y: 0 }],
  2: [
    { x: -0.58, y: 0 },
    { x: 0.58, y: 0 },
  ],
  3: [
    { x: -1.12, y: 0 },
    { x: 0, y: 0 },
    { x: 1.12, y: 0 },
  ],
  4: [
    { x: -0.58, y: -0.55 },
    { x: 0.58, y: -0.55 },
    { x: -0.58, y: 0.55 },
    { x: 0.58, y: 0.55 },
  ],
  5: [
    { x: -1.12, y: -0.55 },
    { x: 0, y: -0.55 },
    { x: 1.12, y: -0.55 },
    { x: -0.58, y: 0.55 },
    { x: 0.58, y: 0.55 },
  ],
  6: [
    { x: -1.12, y: -0.55 },
    { x: 0, y: -0.55 },
    { x: 1.12, y: -0.55 },
    { x: -1.12, y: 0.55 },
    { x: 0, y: 0.55 },
    { x: 1.12, y: 0.55 },
  ],
};

const TOKEN_SLOTS = {
  1: [
    { left: 50, top: 50 },
  ],
  2: [
    { left: 33, top: 50 },
    { left: 67, top: 50 },
  ],
  3: [
    { left: 33, top: 62 },
    { left: 67, top: 62 },
    { left: 50, top: 33 },
  ],
  4: [
    { left: 32, top: 32 },
    { left: 68, top: 32 },
    { left: 32, top: 68 },
    { left: 68, top: 68 },
  ],
  5: [
    { left: 25, top: 31 },
    { left: 50, top: 31 },
    { left: 75, top: 31 },
    { left: 37, top: 69 },
    { left: 63, top: 69 },
  ],
  6: [
    { left: 25, top: 31 },
    { left: 50, top: 31 },
    { left: 75, top: 31 },
    { left: 25, top: 69 },
    { left: 50, top: 69 },
    { left: 75, top: 69 },
  ],
};

const CARGO_LABELS = {
  coin: 'монета',
  crown: 'корона',
};

const CARGO_ACTION_LABELS = {
  'take-coin': 'Взять монету',
  'take-crown': 'Взять корону',
  drop: 'Оставить',
  'use-airplane': 'Использовать самолёт',
  'use-rum': 'Использовать ром',
  'give-rum': 'Дать ром',
  swear: 'Выругаться',
  advance: 'Шаг вперёд',
};

/* ===== DOM ===== */

function createAvatar(token, className) {
  const isCharacter = token.kind === 'character';
  const image = document.createElement('img');
  image.className = className;
  image.src = isCharacter
    ? ASSETS.characterPortrait(token.characterId)
    : ASSETS.portrait(token.ownerId, token.num);
  image.alt = '';
  image.draggable = false;
  image.dataset.tokenKind = isCharacter ? 'character' : 'pirate';
  image.addEventListener('error', () => {
    const placeholder = document.createElement('span');
    placeholder.className = `${className} portrait-placeholder`;
    placeholder.dataset.player = String(token.ownerId);
    placeholder.dataset.tokenKind = isCharacter ? 'character' : 'pirate';
    if (isCharacter) {
      const name = GameLogic.tokenName(token);
      placeholder.textContent = name ? name[0] : '?';
    } else {
      placeholder.textContent = String(token.num);
    }
    image.replaceWith(placeholder);
  });
  return image;
}

function createStatChip(state, playerIndex, statDef) {
  const chip = document.createElement('span');
  chip.className = 'stat-chip';

  const icon = document.createElement('img');
  icon.className = 'stat-icon';
  icon.src = statDef.icon;
  icon.alt = '';
  icon.draggable = false;
  icon.addEventListener('error', () => {
    const placeholder = document.createElement('span');
    placeholder.className = 'stat-icon-fallback';
    placeholder.textContent = statDef.label[0];
    icon.replaceWith(placeholder);
  });

  const value = document.createElement('span');
  value.className = 'stat-value';
  value.textContent = GameLogic.statDisplayValue(state, playerIndex, statDef.key);

  chip.append(icon, value);
  return chip;
}

function createLootChip(kind, amount) {
  const chip = document.createElement('span');
  chip.className = `loot-chip loot-chip-${kind}`;
  chip.setAttribute('aria-label', kind === 'coin'
    ? `Монеты: ${amount}`
    : 'Корона: +3 золота');

  const icon = kind === 'coin'
    ? document.createElement('img')
    : document.createElement('span');
  icon.className = kind === 'coin'
    ? 'loot-icon loot-icon-coin loot-icon-art'
    : `loot-icon loot-icon-${kind}`;
  icon.setAttribute('aria-hidden', 'true');
  if (kind === 'coin') {
    icon.src = ASSETS.goldIcon;
    icon.alt = '';
    icon.draggable = false;
    icon.addEventListener('error', () => {
      const fallback = document.createElement('span');
      fallback.className = 'loot-icon loot-icon-coin';
      fallback.setAttribute('aria-hidden', 'true');
      icon.replaceWith(fallback);
    });
  } else if (kind === 'crown') {
    icon.textContent = '♛';
  }

  const value = document.createElement('span');
  value.className = 'loot-value';
  value.textContent = kind === 'coin' ? String(amount) : '+3';

  chip.append(icon, value);
  return chip;
}

function renderCellLootBadge(cellEl, cell, loot) {
  const existing = cellEl.querySelector('.cell-loot-badge');
  if (existing) existing.remove();
  if (!cell || !cell.faceUp) return;
  const coins = loot ? loot.coins : cell.coins;
  const crowns = loot ? loot.crowns : cell.crowns;
  if (!(coins > 0) && !(crowns > 0)) return;

  const badge = document.createElement('span');
  badge.className = 'cell-loot-badge';
  badge.setAttribute('aria-hidden', 'true');
  if (coins > 0) badge.appendChild(createLootChip('coin', coins));
  if (crowns > 0) badge.appendChild(createLootChip('crown', crowns));
  cellEl.appendChild(badge);
}

function renderCellFaceCount(cellEl, type) {
  const existing = cellEl.querySelector('.cell-face-count');
  if (existing) existing.remove();
  const count = GameLogic.cellFaceCount(type);
  if (count == null) return;
  const badge = document.createElement('span');
  badge.className = 'cell-face-count';
  badge.setAttribute('aria-hidden', 'true');
  badge.textContent = String(count);
  cellEl.appendChild(badge);
}

function createTokenElement(token, stackSize, selectedTokenId) {
  const element = document.createElement('div');
  const kind = token.kind === 'character' ? 'character' : 'pirate';
  element.className = `token token-count-${Math.min(stackSize, 6)} token-kind-${kind}`;
  element.dataset.player = String(token.ownerId);
  element.dataset.tokenId = String(token.id);
  element.dataset.tokenKind = kind;
  if (kind === 'character') element.dataset.characterId = token.characterId;
  if (token.id === selectedTokenId) element.classList.add('token-selected');
  if (token.inCave) element.classList.add('token-in-cave');

  /* На поле и пираты, и присоединённые персонажи — нумерованные кружки:
   * персонаж отличается коричневой заливкой, а портрет остаётся в панелях. */
  const circle = document.createElement('span');
  circle.className = 'token-circle';
  circle.textContent = token.num != null ? String(token.num) : '?';
  element.appendChild(circle);
  if (token.inCave) {
    const cave = document.createElement('span');
    cave.className = 'token-cave-badge';
    cave.textContent = '🕳';
    cave.setAttribute('aria-label', 'В пещере');
    cave.title = 'В пещере';
    element.appendChild(cave);
  }
  return element;
}

function renderTokens(state, board) {
  for (const cell of board.querySelectorAll('.cell')) {
    const x = Number(cell.dataset.x);
    const y = Number(cell.dataset.y);
    for (const oldToken of Array.from(cell.querySelectorAll('.token'))) oldToken.remove();

    const stack = GameLogic.tokensAt(state, x, y).sort((a, b) => a.id - b.id);
    if (stack.length === 0) continue;
    const slots = TOKEN_SLOTS[Math.min(stack.length, 6)] || TOKEN_SLOTS[1];

    stack.forEach((token, index) => {
      const element = createTokenElement(token, stack.length, state.selectedTokenId);
      if (token.stuck && token.stuck.type === 'rotate') {
        const cell = GameLogic.cellAt(state, x, y);
        const total = cell ? GameLogic.cellFaceCount(cell) : null;
        if (total != null) {
          const badge = document.createElement('span');
          badge.className = 'token-step-badge';
          badge.setAttribute('aria-hidden', 'true');
          badge.textContent = `${token.stuck.step}/${total}`;
          element.appendChild(badge);
        }
      }
      const slot = slots[index] || slots[slots.length - 1];
      element.style.left = `${slot.left}%`;
      element.style.top = `${slot.top}%`;
      cell.appendChild(element);
    });

  }
}

/* Открытые клетки показывают лицо из assets/cells/<art>.png, а пока файла нет —
 * заглушку: тон типа и символ. Закрытые остаются фрагментами общей карты;
 * в режиме разработчика их лица можно временно показать переключателем. */
function renderCells(state, board, onArtReady, devReveal = false) {
  for (const cellEl of board.querySelectorAll('.cell')) {
    const x = Number(cellEl.dataset.x);
    const y = Number(cellEl.dataset.y);
    const cell = GameLogic.cellAt(state, x, y);
    const displayMode = GameLogic.cellDisplayMode(state, cell, devReveal);
    const isOpen = displayMode === 'open';
    const showFace = displayMode !== 'closed';
    cellEl.classList.toggle('cell-open', isOpen);
    cellEl.classList.toggle('cell-dev-reveal', displayMode === 'dev-reveal');
    cellEl.classList.toggle('cell-peek-reveal', displayMode === 'peek');
    const glyph = cellEl.querySelector('.cell-glyph');
    const existingBadge = cellEl.querySelector('.cell-loot-badge');
    if (existingBadge) existingBadge.remove();
    const existingCount = cellEl.querySelector('.cell-face-count');
    if (existingCount) existingCount.remove();

    if (!showFace) {
      cellEl.classList.remove('has-face-art');
      cellEl.removeAttribute('data-tone');
      cellEl.removeAttribute('data-cell-type');
      cellEl.style.removeProperty('--cell-face-image');
      cellEl.style.removeProperty('--cell-rotation');
      if (glyph) glyph.remove();
      cellEl.setAttribute('aria-label', `Клетка ${x}, ${y}, закрыта`);
      continue;
    }

    const type = GameLogic.getCellType(cell.typeId);
    cellEl.dataset.cellType = type.id;
    cellEl.dataset.tone = type.tone;
    const rotation = Number.isInteger(cell.rotation) ? cell.rotation : 0;
    cellEl.style.setProperty('--cell-rotation', `${rotation * 90}deg`);
    const loot = isOpen ? GameLogic.cellLootWithCargo(state, x, y) : null;
    const lootParts = [];
    if (loot && loot.coins > 0) lootParts.push(`монет: ${loot.coins}`);
    if (loot && loot.crowns > 0) lootParts.push('корона: +3');
    const lootSuffix = lootParts.length > 0 ? `, ${lootParts.join(', ')}` : '';
    const closedSuffix = isOpen ? '' : ', закрыта';
    cellEl.setAttribute('aria-label', `Клетка ${x}, ${y}: ${type.name}${lootSuffix}${closedSuffix}`);

    const artState = ensureCellArt(type.art, onArtReady);
    cellEl.classList.toggle('has-face-art', artState === true);
    if (artState === true) {
      cellEl.style.setProperty('--cell-face-image', `url("${ASSETS.cell(type.art)}")`);
      if (glyph) glyph.remove();
      renderCellFaceCount(cellEl, type);
    } else {
      cellEl.style.removeProperty('--cell-face-image');
      if (!glyph) {
        const span = document.createElement('span');
        span.className = 'cell-glyph';
        span.dataset.len = String(type.symbol.length);
        span.setAttribute('aria-hidden', 'true');
        span.textContent = type.symbol;
        cellEl.prepend(span);
      } else {
        glyph.dataset.len = String(type.symbol.length);
        glyph.textContent = type.symbol;
      }
    }
    if (isOpen) renderCellLootBadge(cellEl, cell, loot);
  }
}

function ensureCoastalFrame(board) {
  let frame = document.getElementById('coastal-frame');
  if (!frame) {
    frame = document.createElement('div');
    frame.className = 'coastal-frame';
    frame.id = 'coastal-frame';
    frame.setAttribute('aria-label', 'Прибрежная рамка');
    board.parentElement.insertBefore(frame, board);
  }
  return frame;
}

function getFrameMetrics(frame, board) {
  const frameRect = frame.getBoundingClientRect();
  const boardRect = board.getBoundingClientRect();
  const hasLayout = frameRect.width > 0 && frameRect.height > 0 && boardRect.width > 0;
  return { frameRect, boardRect, hasLayout };
}

/* Центр водной клетки на рамке: координаты кольца от -1 до 11. */
function waterCellPosition({ frameRect, boardRect, hasLayout }, x, y) {
  if (!hasLayout) {
    return {
      left: ((x + 1.5) / (BOARD_SIZE + 2)) * 100,
      top: ((y + 1.5) / (BOARD_SIZE + 2)) * 100,
    };
  }
  return {
    left: ((boardRect.left - frameRect.left + ((x + 0.5) / BOARD_SIZE) * boardRect.width) / frameRect.width) * 100,
    top: ((boardRect.top - frameRect.top + ((y + 0.5) / BOARD_SIZE) * boardRect.height) / frameRect.height) * 100,
  };
}

/* Водное кольцо и фишки в воде живут на рамке, а не на клетках острова. */
function renderWater(state, board) {
  const frame = ensureCoastalFrame(board);
  frame.querySelectorAll('.water-cell').forEach((element) => element.remove());
  const metrics = getFrameMetrics(frame, board);
  for (const cell of WATER_CELLS) {
    const element = document.createElement('button');
    element.type = 'button';
    element.className = 'water-cell';
    element.dataset.x = String(cell.x);
    element.dataset.y = String(cell.y);
    element.setAttribute('aria-label', `Вода ${cell.x}, ${cell.y}`);
    const position = waterCellPosition(metrics, cell.x, cell.y);
    element.style.left = `${position.left}%`;
    element.style.top = `${position.top}%`;

    const stack = GameLogic.tokensAt(state, cell.x, cell.y)
      .filter((token) => !token.dead && token.inWater)
      .sort((a, b) => a.id - b.id);
    if (stack.length > 0) {
      const slots = TOKEN_SLOTS[Math.min(stack.length, 6)] || TOKEN_SLOTS[1];
      stack.forEach((token, index) => {
        const tokenElement = createTokenElement(token, stack.length, state.selectedTokenId);
        const slot = slots[index] || slots[slots.length - 1];
        tokenElement.style.left = `${slot.left}%`;
        tokenElement.style.top = `${slot.top}%`;
        element.appendChild(tokenElement);
      });
    }
    frame.appendChild(element);
  }
}

function renderShips(state, board, pendingTarget, freeMove = false) {
  const frame = ensureCoastalFrame(board);
  frame.querySelectorAll('.ship, .ship-move-target').forEach((element) => element.remove());

  const { frameRect, boardRect, hasLayout } = getFrameMetrics(frame, board);
  const waterTop = hasLayout
    ? ((boardRect.top - frameRect.top) / 2 / frameRect.height) * 100
    : 4;
  const waterBottom = 100 - waterTop;
  const waterLeft = hasLayout
    ? ((boardRect.left - frameRect.left) / 2 / frameRect.width) * 100
    : 4;
  const waterRight = 100 - waterLeft;
  const framePosition = (side, index) => {
    if (side === 'north' || side === 'south') {
      const x = hasLayout
        ? ((boardRect.left - frameRect.left + ((index + 0.5) / BOARD_SIZE) * boardRect.width) / frameRect.width) * 100
        : ((index + 1) / (BOARD_SIZE + 1)) * 100;
      return { left: x, top: side === 'north' ? waterTop : waterBottom };
    }
    const y = hasLayout
      ? ((boardRect.top - frameRect.top + ((index + 0.5) / BOARD_SIZE) * boardRect.height) / frameRect.height) * 100
      : ((index + 1) / (BOARD_SIZE + 1)) * 100;
    return { left: side === 'west' ? waterLeft : waterRight, top: y };
  };

  for (const ship of state.ships) {
    const element = document.createElement('button');
    element.type = 'button';
    element.className = 'ship';
    element.dataset.player = String(ship.ownerId);
    element.dataset.shipId = String(ship.id);
    element.dataset.side = ship.side;
    element.dataset.heading = ship.heading || GameLogic.defaultShipHeading(ship.side);
    element.setAttribute('aria-label', `Корабль команды ${ship.ownerId + 1}`);
    const shipIndex = ship.side === 'north' || ship.side === 'south' ? ship.x : ship.y;
    const shipPosition = framePosition(ship.side, shipIndex);
    element.style.left = `${shipPosition.left}%`;
    element.style.top = `${shipPosition.top}%`;

    if (ship.id === state.selectedShipId) element.classList.add('selected');
    const isValidTarget = state.selectedTokenId != null
      && (GameLogic.isReturnValid(state, ship.id)
        || (freeMove && GameLogic.isMoveValid(state, ship.x, ship.y, { freeMove: true })));
    if (isValidTarget) element.classList.add('valid-target');
    const activePlayer = state.players[state.activePlayerIndex];
    const isCollisionTarget = Boolean(activePlayer)
      && !GameLogic._isAllied(ship.ownerId, activePlayer.id)
      && state.selectedTokenId != null
      && GameLogic.isMoveValid(state, ship.x, ship.y);
    if (isCollisionTarget) element.classList.add('collision-target');
    if (pendingTarget && pendingTarget.type === 'ship' && pendingTarget.shipId === ship.id) {
      element.classList.add('target');
    }
    if (pendingTarget && typeof pendingTarget.x === 'number'
      && pendingTarget.x === ship.x && pendingTarget.y === ship.y) {
      element.classList.add('target');
    }

    const stack = document.createElement('span');
    stack.className = 'ship-stack';
    // Корпус лежит вдоль берега: у северной и южной сторон он горизонтальный,
    // у западной и восточной — вертикальный.
    const vertical = ship.side === 'west' || ship.side === 'east';
    const crew = GameLogic.tokensOnShip(state, ship.id);
    const slots = TOKEN_SLOTS[Math.min(Math.max(crew.length, 1), 6)] || TOKEN_SLOTS[1];
    crew.forEach((token, index) => {
      const tokenElement = createTokenElement(token, crew.length, state.selectedTokenId);
      const slot = slots[index] || slots[slots.length - 1];
      tokenElement.style.left = `${vertical ? slot.top : slot.left}%`;
      tokenElement.style.top = `${vertical ? slot.left : slot.top}%`;
      stack.appendChild(tokenElement);
    });
    element.appendChild(stack);
    frame.appendChild(element);
  }

  const selectedShip = GameLogic.getShipById(state, state.selectedShipId);
  if (!selectedShip) return;
  const side = GameLogic.FRAME_SIDES[selectedShip.side];
  const currentIndex = GameLogic.sideIndexOf(selectedShip);
  [currentIndex - 1, currentIndex + 1].forEach((targetIndex) => {
    if (targetIndex < 0 || targetIndex >= side.positions.length) return;
    const target = side.positions[targetIndex];
    if (!GameLogic.isShipMoveValid(state, target.x, target.y)) return;
    const moveTarget = document.createElement('button');
    moveTarget.type = 'button';
    moveTarget.className = 'ship-move-target';
    moveTarget.dataset.shipId = String(selectedShip.id);
    moveTarget.dataset.x = String(target.x);
    moveTarget.dataset.y = String(target.y);
    moveTarget.dataset.player = String(selectedShip.ownerId);
    moveTarget.setAttribute('aria-label', `Переместить корабль на воду ${target.x}, ${target.y}`);
    const targetPosition = framePosition(selectedShip.side, targetIndex);
    moveTarget.style.left = `${targetPosition.left}%`;
    moveTarget.style.top = `${targetPosition.top}%`;
    if (pendingTarget && pendingTarget.type === 'shipMove'
      && pendingTarget.shipId === selectedShip.id
      && pendingTarget.x === target.x && pendingTarget.y === target.y) {
      moveTarget.classList.add('target');
    }
    frame.appendChild(moveTarget);
  });
}

function renderTarget(board, pendingTarget) {
  for (const cell of board.querySelectorAll('.cell')) {
    const isTarget = Boolean(pendingTarget)
      && Number(cell.dataset.x) === pendingTarget.x
      && Number(cell.dataset.y) === pendingTarget.y;
    cell.classList.toggle('target', isTarget);
  }
  const frame = document.getElementById('coastal-frame');
  if (!frame) return;
  for (const cell of frame.querySelectorAll('.water-cell')) {
    const isTarget = Boolean(pendingTarget)
      && Number(cell.dataset.x) === pendingTarget.x
      && Number(cell.dataset.y) === pendingTarget.y;
    cell.classList.toggle('target', isTarget);
  }
}

function renderSelectedCell(board, selectedCell) {
  for (const cell of board.querySelectorAll('.cell')) {
    const isSelected = Boolean(selectedCell)
      && Number(cell.dataset.x) === selectedCell.x
      && Number(cell.dataset.y) === selectedCell.y;
    cell.classList.toggle('selected', isSelected);
  }
  const frame = document.getElementById('coastal-frame');
  if (!frame) return;
  for (const cell of frame.querySelectorAll('.water-cell')) {
    const isSelected = Boolean(selectedCell)
      && Number(cell.dataset.x) === selectedCell.x
      && Number(cell.dataset.y) === selectedCell.y;
    cell.classList.toggle('selected', isSelected);
  }
}

function isPendingOption(state, x, y) {
  const pending = state && state.pendingChoice;
  if (!pending || !Array.isArray(pending.options)) return false;
  return pending.options.some((option) => option.x === x && option.y === y);
}

const COMPLEX_PENDING_KINDS = new Set(['arrow', 'horse', 'airplane', 'lighthouse', 'cave', 'earthquake']);

function isPendingSelected(state, x, y) {
  const pending = state && state.pendingChoice;
  if (!pending || !Array.isArray(pending.selected)) return false;
  return pending.selected.some((cell) => cell.x === x && cell.y === y);
}

function isPendingCandidate(state, x, y) {
  const pending = state && state.pendingChoice;
  if (!pending || !pending.candidate) return false;
  return pending.candidate.x === x && pending.candidate.y === y;
}

function renderValidTargets(state, board, freeMove = false) {
  const hasPending = Boolean(state.pendingChoice);
  const complexPending = hasPending && COMPLEX_PENDING_KINDS.has(state.pendingChoice.kind);
  for (const cell of board.querySelectorAll('.cell')) {
    const x = Number(cell.dataset.x);
    const y = Number(cell.dataset.y);
    if (hasPending) {
      const option = isPendingOption(state, x, y);
      const selected = complexPending && isPendingSelected(state, x, y);
      const candidate = complexPending && isPendingCandidate(state, x, y);
      cell.classList.toggle('valid-target', option && !complexPending);
      cell.classList.toggle('pending-target', option && complexPending && !selected && !candidate);
      cell.classList.toggle('pending-candidate', candidate);
      cell.classList.toggle('pending-selected', selected);
    } else {
      cell.classList.remove('pending-target', 'pending-candidate', 'pending-selected');
      cell.classList.toggle('valid-target', GameLogic.isMoveValid(state, x, y, { freeMove }));
    }
  }
  const frame = document.getElementById('coastal-frame');
  if (!frame) return;
  const activePlayer = state.players[state.activePlayerIndex];
  for (const cell of frame.querySelectorAll('.water-cell')) {
    const x = Number(cell.dataset.x);
    const y = Number(cell.dataset.y);
    if (hasPending) {
      const option = isPendingOption(state, x, y);
      const selected = complexPending && isPendingSelected(state, x, y);
      const candidate = complexPending && isPendingCandidate(state, x, y);
      cell.classList.toggle('valid-target', option && !complexPending);
      cell.classList.toggle('pending-target', option && complexPending && !selected && !candidate);
      cell.classList.toggle('pending-candidate', candidate);
      cell.classList.toggle('pending-selected', selected);
      continue;
    }
    cell.classList.remove('pending-target', 'pending-candidate', 'pending-selected');
    const ship = GameLogic.shipAt(state, x, y);
    const enemyShipHere = Boolean(ship && activePlayer && !GameLogic._isAllied(ship.ownerId, activePlayer.id));
    cell.classList.toggle('valid-target', !enemyShipHere && GameLogic.isMoveValid(state, x, y, { freeMove }));
  }
  for (const shipElement of frame.querySelectorAll('.ship')) {
    if (hasPending) {
      const ship = GameLogic.getShipById(state, Number(shipElement.dataset.shipId));
      const option = Boolean(ship) && isPendingOption(state, ship.x, ship.y);
      const selected = complexPending && Boolean(ship) && isPendingSelected(state, ship.x, ship.y);
      const candidate = complexPending && Boolean(ship) && isPendingCandidate(state, ship.x, ship.y);
      shipElement.classList.toggle('valid-target', option && !complexPending);
      shipElement.classList.toggle('pending-target', option && complexPending && !selected && !candidate);
      shipElement.classList.toggle('pending-candidate', candidate);
      shipElement.classList.toggle('pending-selected', selected);
    } else {
      shipElement.classList.remove('pending-target', 'pending-candidate', 'pending-selected');
    }
  }
}

function renderShipTargets(state, board, pendingTarget, freeMove = false) {
  const frame = document.getElementById('coastal-frame');
  if (!frame) return;
  for (const shipElement of frame.querySelectorAll('.ship')) {
    const shipId = Number(shipElement.dataset.shipId);
    const ship = GameLogic.getShipById(state, shipId);
    const freeTarget = Boolean(freeMove && ship && state.selectedTokenId != null
      && GameLogic.isMoveValid(state, ship.x, ship.y, { freeMove: true }));
    shipElement.classList.toggle(
      'valid-target',
      state.selectedTokenId != null && (GameLogic.isReturnValid(state, shipId) || freeTarget),
    );
    const pendingShip = Boolean(pendingTarget && pendingTarget.type === 'ship' && pendingTarget.shipId === shipId);
    const pendingCollision = Boolean(
      ship && pendingTarget
      && typeof pendingTarget.x === 'number'
      && pendingTarget.x === ship.x && pendingTarget.y === ship.y
    );
    shipElement.classList.toggle('target', pendingShip || pendingCollision);
  }
}

function renderPanel(state, board, panel, panelCell) {
  panel.textContent = '';
  const footer = panel.closest('.game-footer');
  if (footer) footer.classList.remove('is-two-rows');

  const group = document.createElement('div');
  group.className = 'crew-avatar-group';
  panel.appendChild(group);

  if (!panelCell) return;

  const ownTokens = panelCell.type === 'ship'
    ? GameLogic.ownTokensOnShip(state, panelCell.shipId)
    : GameLogic.ownTokensAt(state, panelCell.x, panelCell.y);
  if (ownTokens.length === 0) return;

  const twoRows = ownTokens.length > 3;
  if (twoRows) {
    group.classList.add('is-two-rows');
    if (footer) footer.classList.add('is-two-rows');
  }
  const rows = twoRows
    ? [ownTokens.slice(0, 3), ownTokens.slice(3)]
    : [ownTokens];
  const slots = AVATAR_SLOTS[Math.min(ownTokens.length, 6)] || AVATAR_SLOTS[1];

  rows.forEach((rowTokens, rowIndex) => {
    const row = document.createElement('div');
    row.className = 'crew-avatar-row';
    for (const token of rowTokens) {
      const tokenIndex = ownTokens.indexOf(token);
      const button = document.createElement('button');
      button.type = 'button';
      button.className = 'panel-avatar';
      button.dataset.tokenId = String(token.id);
      button.dataset.tokenKind = token.kind === 'character' ? 'character' : 'pirate';
      button.setAttribute('aria-label', `Выбрать: ${GameLogic.tokenName(token)}`);
      const slot = slots[tokenIndex] || { x: 0, y: rowIndex === 0 ? -0.55 : 0.55 };
      button.style.setProperty('--avatar-x', String(slot.x));
      button.style.setProperty('--avatar-y', String(slot.y));

      const isSelected = token.id === state.selectedTokenId;
      if (isSelected) {
        button.classList.add('is-visible');
      } else {
        button.classList.add('is-silhouette');
      }

      button.appendChild(createAvatar(token, 'panel-art'));
      const name = document.createElement('span');
      name.className = 'avatar-name';
      name.textContent = GameLogic.tokenName(token);
      button.appendChild(name);
      row.appendChild(button);
    }
    group.appendChild(row);
  });
}

function renderCrewList(state, container) {
  container.textContent = '';

  for (const player of state.players) {
    const card = document.createElement('section');
    card.className = 'crew-card';
    card.dataset.player = String(player.id);
    if (player.id === state.players[state.activePlayerIndex].id) {
      card.classList.add('is-active');
    }

    const header = document.createElement('h2');
    header.className = 'crew-name';
    header.textContent = player.name;

    const stats = document.createElement('div');
    stats.className = 'stat-row';
    for (const statDef of GameLogic.STAT_DEFS) {
      stats.appendChild(createStatChip(state, player.id, statDef));
    }

    const roster = document.createElement('ul');
    roster.className = 'roster';
    for (let num = 1; num <= GameLogic.TOKENS_PER_PLAYER; num += 1) {
      const item = document.createElement('li');
      item.className = 'roster-item';
      const pirateToken = state.tokens.find((token) => (
        token.ownerId === player.id && token.kind === 'pirate' && token.num === num
      ));
      if (pirateToken && pirateToken.dead) item.classList.add('is-dead');
      item.appendChild(createAvatar({ ownerId: player.id, num, kind: 'pirate', characterId: null }, 'roster-avatar'));
      const name = document.createElement('span');
      name.className = 'roster-name';
      name.textContent = GameLogic.characterName(player.id, num);
      item.appendChild(name);
      roster.appendChild(item);
    }

    const characters = state.tokens
      .filter((token) => token.ownerId === player.id && token.kind === 'character')
      .sort((a, b) => a.id - b.id);
    for (const token of characters) {
      const item = document.createElement('li');
      item.className = 'roster-item roster-character';
      if (token.dead) item.classList.add('is-dead');
      item.dataset.characterId = token.characterId;
      item.appendChild(createAvatar(token, 'roster-avatar'));
      const name = document.createElement('span');
      name.className = 'roster-name';
      name.textContent = GameLogic.tokenLabel(token);
      item.appendChild(name);
      roster.appendChild(item);
    }

    card.append(header, stats, roster);
    container.appendChild(card);
  }
}

/* Крупный план выбранной клетки: картинка или заглушка, название и описание.
 * Закрытая клетка показывает рубашку и не раскрывает тип. Предпросмотр только
 * читает состояние через peekCell и ничего не начисляет. */
function createCellPreview(state, selectedCell, onArtReady, devReveal = false) {
  const section = document.createElement('section');
  section.className = 'cell-preview';

  const art = document.createElement('div');
  art.className = 'cell-preview-art';

  const header = document.createElement('div');
  header.className = 'cell-preview-head';

  const name = document.createElement('h3');
  name.className = 'cell-preview-name';
  header.appendChild(name);

  const description = document.createElement('p');
  description.className = 'cell-preview-desc';

  if (GameLogic.isWaterCell(selectedCell.x, selectedCell.y)) {
    section.classList.add('is-water');
    art.classList.add('cell-preview-water');
    name.textContent = 'Вода';
    description.textContent = 'Пират может проплыть на соседнюю водную клетку или подняться на свой корабль. Груз в воде тонет.';
    section.append(art, header, description);
    return section;
  }

  const peek = GameLogic.peekCell(state, selectedCell.x, selectedCell.y);
  const cellState = GameLogic.cellAt(state, selectedCell.x, selectedCell.y);
  const showFace = Boolean(peek && (
    peek.faceUp
    || Boolean(cellState && cellState.peeked)
    || (devReveal && GameLogic.isDeveloperMode(state))
  ));
  if (!showFace) {
    section.classList.add('is-closed');
    art.classList.add('cell-preview-back');
    art.style.setProperty('--map-x', `${(selectedCell.x / (BOARD_SIZE - 1)) * 100}%`);
    art.style.setProperty('--map-y', `${(selectedCell.y / (BOARD_SIZE - 1)) * 100}%`);
    name.textContent = 'Закрытая клетка';
    description.textContent = 'Откроется, когда пират войдёт на неё.';
  } else {
    const type = peek.type;
    section.dataset.cellType = type.id;
    section.dataset.tone = type.tone;
    const rotation = Number.isInteger(peek.rotation) ? peek.rotation : 0;
    art.style.setProperty('--cell-rotation', `${rotation * 90}deg`);
    name.textContent = type.name;
    description.textContent = type.description;
    const artState = ensureCellArt(type.art, onArtReady);
    if (artState === true) {
      art.classList.add('has-face-art');
      art.style.setProperty('--cell-face-image', `url("${ASSETS.cell(type.art)}")`);
      const count = GameLogic.cellFaceCount(type);
      if (count != null) {
        const badge = document.createElement('span');
        badge.className = 'cell-preview-face-count';
        badge.setAttribute('aria-hidden', 'true');
        badge.textContent = String(count);
        art.appendChild(badge);
      }
    } else {
      const glyph = document.createElement('span');
      glyph.className = 'cell-preview-glyph';
      glyph.dataset.len = String(type.symbol.length);
      glyph.setAttribute('aria-hidden', 'true');
      glyph.textContent = type.symbol;
      art.appendChild(glyph);
    }
  }

  section.append(art, header, description);
  return section;
}

function createSelectedPirateBlock(state) {
  const token = GameLogic.getTokenById(state, state.selectedTokenId);
  const activePlayer = state.players[state.activePlayerIndex];
  if (!token || !activePlayer || token.ownerId !== activePlayer.id) return null;

  const block = document.createElement('section');
  block.className = 'party-pirate';
  block.dataset.player = String(token.ownerId);

  const head = document.createElement('div');
  head.className = 'party-pirate-head';

  const name = document.createElement('span');
  name.className = 'party-pirate-name';
  name.textContent = `Выбран: ${GameLogic.tokenLabel(token)}`;

  const cargo = document.createElement('span');
  cargo.className = 'cargo-indicator';
  const cargoItems = tokenCargoArray(token);
  cargo.dataset.cargo = cargoItems.includes('crown')
    ? 'crown'
    : (cargoItems.includes('coin') ? 'coin' : 'empty');
  if (isTuzemets(token)) {
    const coins = cargoCoins(cargoItems);
    cargo.textContent = `Груз: ${coins === 0 ? 'пусто' : `${coins} ${coins === 1 ? 'монета' : 'монеты'}`}`;
  } else {
    const cargoNames = cargoItems.map((item) => CARGO_LABELS[item] || item);
    cargo.textContent = `Груз: ${cargoNames.length > 0 ? cargoNames.join(', ') : 'пусто'}`;
  }

  head.append(name);
  if (token.inCave) {
    const cave = document.createElement('span');
    cave.className = 'party-pirate-status';
    cave.textContent = 'В пещере';
    head.appendChild(cave);
  }
  head.appendChild(cargo);
  block.appendChild(head);

  const actions = GameLogic.getCargoActions(state, token.id);
  const revivable = GameLogic.getRevivablePirates(state, token.id);
  if (actions.length > 0 || revivable.length > 0) {
    const actionRow = document.createElement('div');
    actionRow.className = 'cargo-actions';
    for (const action of actions) {
      const button = document.createElement('button');
      button.type = 'button';
      button.className = 'cargo-action-button';
      button.dataset.cargoAction = action;
      button.dataset.tokenId = String(token.id);
      button.textContent = CARGO_ACTION_LABELS[action] || action;
      actionRow.appendChild(button);
    }
    for (const deadPirate of revivable) {
      const button = document.createElement('button');
      button.type = 'button';
      button.className = 'cargo-action-button revive-button';
      button.dataset.reviveTokenId = String(deadPirate.id);
      button.dataset.tokenId = String(token.id);
      button.textContent = revivable.length === 1
        ? 'Воскресить пирата'
        : `Воскресить: ${GameLogic.tokenName(deadPirate)}`;
      actionRow.appendChild(button);
    }
    block.appendChild(actionRow);
  }

  return block;
}

function createPendingChoiceHint(state) {
  const pending = state && state.pendingChoice;
  if (!pending || !COMPLEX_PENDING_KINDS.has(pending.kind)) return null;

  let title = '';
  let text = '';
  let progress = '';
  if (pending.kind === 'arrow') {
    title = 'Указатель';
    text = pending.candidate
      ? 'Нажмите на выделенную клетку ещё раз, чтобы пойти туда.'
      : 'Выберите направление: первый клик выделяет, второй подтверждает.';
    progress = `Направлений: ${pending.options.length}`;
  } else if (pending.kind === 'horse') {
    title = 'Скакун';
    text = pending.candidate
      ? 'Нажмите на выделенную клетку ещё раз, чтобы прыгнуть.'
      : 'Выберите клетку приземления: первый клик выделяет, второй подтверждает.';
    progress = `Клеток: ${pending.options.length}`;
  } else if (pending.kind === 'airplane') {
    title = 'Перелёт на биплане';
    text = pending.candidate
      ? 'Нажмите на выделенную клетку ещё раз, чтобы приземлиться.'
      : 'Выберите клетку приземления на острове: первый клик выделяет, второй подтверждает.';
    progress = `${pending.options.length} клеток`;
  } else if (pending.kind === 'lighthouse') {
    const total = Math.min(4, pending.options.length);
    const picked = Array.isArray(pending.selected) ? pending.selected.length : 0;
    title = 'Подсмотр маяка';
    if (pending.awaitingContinue) {
      text = 'Посмотрите подсмотренную клетку и нажмите «Продолжить».';
    } else if (pending.candidate) {
      text = 'Нажмите на выделенную клетку ещё раз, чтобы подсмотреть её.';
    } else {
      text = 'Выберите закрытую клетку для подсмотра: первый клик выделяет, второй подтверждает.';
    }
    progress = `${picked} из ${total}`;
  } else if (pending.kind === 'cave') {
    title = 'Подземный ход';
    text = pending.candidate
      ? 'Нажмите на выделенную клетку ещё раз, чтобы выйти.'
      : 'Выберите пещеру, из которой выйти: первый клик выделяет, второй подтверждает.';
    progress = `Выходов: ${pending.options.length}`;
  } else if (pending.kind === 'earthquake') {
    const picked = Array.isArray(pending.selected) ? pending.selected.length : 0;
    title = 'Разлом';
    if (pending.candidate) {
      text = picked === 0
        ? 'Нажмите на выделенную клетку ещё раз, чтобы выбрать её первой.'
        : 'Нажмите на выделенную клетку ещё раз, чтобы поменять клетки местами.';
    } else {
      text = picked === 0
        ? 'Выберите первую клетку для обмена: первый клик выделяет, второй подтверждает.'
        : 'Выберите вторую клетку для обмена: первый клик выделяет, второй подтверждает.';
    }
    progress = `${picked} из 2`;
  }

  const section = document.createElement('section');
  section.className = 'pending-choice-hint';
  section.dataset.pendingKind = pending.kind;

  const header = document.createElement('div');
  header.className = 'pending-choice-head';
  const heading = document.createElement('h3');
  heading.className = 'pending-choice-title';
  heading.textContent = title;
  header.appendChild(heading);
  if (progress) {
    const badge = document.createElement('span');
    badge.className = 'pending-choice-progress';
    badge.textContent = progress;
    header.appendChild(badge);
  }

  const description = document.createElement('p');
  description.className = 'pending-choice-text';
  description.textContent = text;

  section.append(header, description);
  return section;
}

function renderPartyPanel(state, container, selectedCell, onArtReady, devReveal = false) {
  const card = container.querySelector('.party-card') || container;
  card.textContent = '';
  if (selectedCell) {
    card.appendChild(createCellPreview(state, selectedCell, onArtReady, devReveal));
  }
  const pendingHint = createPendingChoiceHint(state);
  if (pendingHint) card.appendChild(pendingHint);
  const activePlayer = state.players[state.activePlayerIndex];

  const turn = document.createElement('p');
  turn.className = 'party-turn';
  turn.dataset.player = String(activePlayer.id);
  turn.textContent = `Ходит: ${activePlayer.name}`;

  const stats = document.createElement('div');
  stats.className = 'stat-row';
  for (const statDef of GameLogic.STAT_DEFS) {
    stats.appendChild(createStatChip(state, activePlayer.id, statDef));
  }

  const lastEvent = document.createElement('p');
  lastEvent.className = 'party-event';
  lastEvent.textContent = state.lastEvent;

  const meta = document.createElement('div');
  meta.className = 'party-meta';
  const gold = document.createElement('span');
  gold.textContent = `Золото на поле: ${state.goldOnBoard}`;
  const move = document.createElement('span');
  move.textContent = `Ход №${state.moveNumber}`;
  meta.append(gold, move);

  card.append(turn, stats);
  const selectedPirate = createSelectedPirateBlock(state);
  if (selectedPirate) card.appendChild(selectedPirate);
  card.append(lastEvent, meta);
}

let noticeGuardTimer = null;
let noticeShownText = '';

function clearNoticeGuard(overlay) {
  if (noticeGuardTimer != null) {
    window.clearTimeout(noticeGuardTimer);
    noticeGuardTimer = null;
  }
  overlay.classList.remove('notice-guarded');
  const button = overlay.querySelector('.notice-button');
  if (button) button.disabled = false;
}

function renderNotice(state, overlay, text) {
  const notice = GameLogic.shouldShowNotice(state) ? state.notice : '';
  text.textContent = notice;
  overlay.hidden = notice === '';
  if (notice === '') {
    noticeShownText = '';
    clearNoticeGuard(overlay);
    return;
  }
  if (notice === noticeShownText) return;
  noticeShownText = notice;
  clearNoticeGuard(overlay);
  overlay.classList.add('notice-guarded');
  const button = overlay.querySelector('.notice-button');
  if (button) button.disabled = true;
  noticeGuardTimer = window.setTimeout(() => {
    noticeGuardTimer = null;
    overlay.classList.remove('notice-guarded');
    if (button) button.disabled = false;
  }, NOTICE_DISMISS_GUARD_MS);
}

/* Экран результатов: отдельный оверлей поверх поля и панелей. Показывается
 * только у завершённой партии и имеет приоритет над уведомлением notice. */
function renderResults(state, overlay, outcome, list) {
  const visible = GameLogic.isResultsVisible(state);
  overlay.hidden = !visible;
  outcome.textContent = '';
  list.textContent = '';
  if (!visible) return;
  const results = GameLogic.getResults(state);
  const winner = results.winnerId != null
    ? results.players.find((player) => player.id === results.winnerId)
    : null;
  if (results.draw) {
    outcome.textContent = 'Ничья';
  } else if (winner) {
    outcome.textContent = `Победитель: ${winner.name}`;
  }
  for (const player of results.players) {
    const row = document.createElement('li');
    row.className = 'results-row';
    row.dataset.player = String(player.id);
    if (winner && player.id === winner.id) row.classList.add('is-winner');
    const name = document.createElement('span');
    name.className = 'results-name';
    name.textContent = player.name;
    const gold = document.createElement('span');
    gold.className = 'results-gold';
    gold.textContent = `Золото: ${player.gold}`;
    row.append(name, gold);
    list.appendChild(row);
  }
}

function render(state, board, panel, crewList, partyPanel, panelCell, pendingTarget, selectedCell, onArtReady, devReveal = false, freeMove = false) {
  renderCells(state, board, onArtReady, devReveal);
  renderTokens(state, board);
  renderWater(state, board);
  renderShips(state, board, pendingTarget, freeMove);
  renderShipTargets(state, board, pendingTarget, freeMove);
  renderValidTargets(state, board, freeMove);
  renderTarget(board, pendingTarget);
  renderSelectedCell(board, selectedCell);
  renderPanel(state, board, panel, panelCell);
  renderCrewList(state, crewList);
  renderPartyPanel(state, partyPanel, selectedCell, onArtReady, devReveal);
}

function handleCellClick(state, x, y, panelCell, pendingTarget, freeMove = false) {
  // Второй клик по подсвеченной цели выполняет ход; клетка остаётся выбранной.
  if (pendingTarget && pendingTarget.x === x && pendingTarget.y === y) {
    return {
      state: GameLogic.applyMove(state, x, y, { freeMove }),
      panelCell: null,
      pendingTarget: null,
      selectedCell: { x, y },
    };
  }

  // Первый клик по валидной цели — только подсветка, без перемещения.
  // В свободном перемещении клетка со своими пиратами сначала выбирает токен.
  const ownTokensHere = GameLogic.ownTokensAt(state, x, y);
  if (!(freeMove && ownTokensHere.length > 0)
    && GameLogic.isMoveValid(state, x, y, { freeMove })) {
    return { state, panelCell, pendingTarget: { x, y }, selectedCell: { x, y } };
  }

  // Клик по другой клетке снимает подсветку цели и выбирает саму клетку.
  pendingTarget = null;

  const ownTokens = ownTokensHere;
  if (ownTokens.length === 0) {
    return { state, panelCell: null, pendingTarget, selectedCell: { x, y } };
  }

  if (ownTokens.length === 1) {
    return {
      state: GameLogic.selectTokenAt(state, x, y),
      panelCell: { x, y },
      pendingTarget,
      selectedCell: { x, y },
    };
  }

  // Стопка: открываем аватары. Если в этой стопке уже выбран токен — не сбрасываем его.
  const selected = GameLogic.getTokenById(state, state.selectedTokenId);
  const selectedHere = selected && selected.x === x && selected.y === y;
  return {
    state: selectedHere ? state : { ...state, selectedTokenId: ownTokens[0].id },
    panelCell: { x, y },
    pendingTarget,
    selectedCell: { x, y },
  };
}

function handleShipClick(state, shipId, pendingTarget) {
  if (pendingTarget && pendingTarget.type === 'ship' && pendingTarget.shipId === shipId) {
    return {
      state: GameLogic.applyReturn(state, shipId),
      panelCell: null,
      pendingTarget: null,
      selectedCell: null,
    };
  }

  if (state.selectedTokenId != null && GameLogic.isReturnValid(state, shipId)) {
    return {
      state,
      panelCell: null,
      pendingTarget: { type: 'ship', shipId },
      selectedCell: null,
    };
  }

  return {
    state: GameLogic.selectShip(state, shipId),
    panelCell: { type: 'ship', shipId },
    pendingTarget: null,
    selectedCell: null,
  };
}

/* Очищает поле и панели, когда партия ещё не выбрана или сброшена. */
function clearBoardView(board, panel, crewList, partyPanel) {
  for (const cell of board.querySelectorAll('.cell')) {
    cell.classList.remove(
      'cell-open',
      'cell-dev-reveal',
      'cell-peek-reveal',
      'has-face-art',
      'selected',
      'target',
      'valid-target',
      'pending-target',
      'pending-candidate',
      'pending-selected',
    );
    cell.removeAttribute('data-tone');
    cell.removeAttribute('data-cell-type');
    cell.style.removeProperty('--cell-face-image');
    cell.style.removeProperty('--cell-rotation');
    cell.querySelectorAll('.cell-glyph, .cell-loot-badge, .token').forEach((element) => element.remove());
    cell.setAttribute('aria-label', `Клетка ${cell.dataset.x}, ${cell.dataset.y}, закрыта`);
  }
  const frame = document.getElementById('coastal-frame');
  if (frame) frame.querySelectorAll('.ship, .ship-move-target, .water-cell').forEach((element) => element.remove());
  panel.textContent = '';
  const footer = panel.closest('.game-footer');
  if (footer) footer.classList.remove('is-two-rows');
  crewList.textContent = '';
  const card = partyPanel.querySelector('.party-card') || partyPanel;
  card.textContent = '';
}

function initGame() {
  const board = document.getElementById('board');
  const boardStage = board ? (board.closest('.board-stage') || board.parentElement) : null;
  const panel = document.getElementById('crew-panel');
  const crewList = document.getElementById('crew-list');
  const partyPanel = document.getElementById('party-panel');
  const startOverlay = document.getElementById('start-overlay');
  const startMessage = document.getElementById('start-message');
  const noticeOverlay = document.getElementById('notice-overlay');
  const noticeText = document.getElementById('notice-text');
  const noticeOk = document.getElementById('notice-ok');
  const peekOverlay = document.getElementById('peek-overlay');
  const peekText = document.getElementById('peek-text');
  const peekContinue = document.getElementById('peek-continue');
  const peekTimer = document.getElementById('peek-timer');
  const newGameButton = document.getElementById('new-game-button');
  const devRevealButton = document.getElementById('dev-reveal-toggle');
  const devFreeMoveButton = document.getElementById('dev-free-move-toggle');
  const devResetButton = document.getElementById('dev-reset-used');
  const hintsToggle = document.getElementById('hints-toggle');
  const hintOverlay = document.getElementById('hint-overlay');
  const hintArt = document.getElementById('hint-art');
  const hintTitle = document.getElementById('hint-title');
  const hintText = document.getElementById('hint-text');
  const hintWarning = document.getElementById('hint-warning');
  const hintOk = document.getElementById('hint-ok');
  const resultsOverlay = document.getElementById('results-overlay');
  const resultsOutcome = document.getElementById('results-outcome');
  const resultsList = document.getElementById('results-list');
  const resultsNewGame = document.getElementById('results-new-game');
  if (!board || !boardStage || !panel || !crewList || !partyPanel
    || !startOverlay || !noticeOverlay || !noticeText || !noticeOk
    || !peekOverlay || !peekText || !peekContinue || !peekTimer || !newGameButton
    || !devRevealButton || !devFreeMoveButton || !devResetButton || !hintsToggle
    || !hintOverlay || !hintArt || !hintTitle || !hintText || !hintWarning || !hintOk
    || !resultsOverlay || !resultsOutcome || !resultsList || !resultsNewGame) return;

  const fragment = document.createDocumentFragment();
  for (let y = 0; y < BOARD_SIZE; y += 1) {
    for (let x = 0; x < BOARD_SIZE; x += 1) {
      if (isCornerCell(x, y)) {
        const corner = document.createElement('div');
        corner.className = 'cell-corner';
        corner.setAttribute('aria-hidden', 'true');
        fragment.appendChild(corner);
        continue;
      }

      const cell = document.createElement('button');
      cell.type = 'button';
      cell.className = 'cell';
      cell.dataset.x = String(x);
      cell.dataset.y = String(y);
      cell.style.setProperty('--map-x', `${(x / (BOARD_SIZE - 1)) * 100}%`);
      cell.style.setProperty('--map-y', `${(y / (BOARD_SIZE - 1)) * 100}%`);
      cell.setAttribute('aria-label', `Клетка ${x}, ${y}, закрыта`);
      fragment.appendChild(cell);
    }
  }
  board.appendChild(fragment);

  loadBoardMap();
  loadTextureFlag(ASSETS.sea, 'has-sea-art');
  loadTextureFlag(ASSETS.ship, 'has-ship-art');

  let state = loadSavedGame();
  let panelCell = null;
  let pendingTarget = null;
  let selectedCell = null;
  if (state && state.pendingChoice) {
    const focus = state.pendingChoice.candidate || state.pendingChoice.picked;
    if (focus) selectedCell = { x: focus.x, y: focus.y };
  }
  const settings = loadSettings();
  let pendingHints = null;
  let hintShownKey = '';
  let inputLocked = false;
  let previewTimer = null;
  let peekTimerId = null;
  let peekSecondsLeft = 0;
  let peekOverlayShown = false;
  const PEEK_CONTINUE_SECONDS = 10;

  const cancelPreviewPlayback = () => {
    if (previewTimer != null) {
      window.clearTimeout(previewTimer);
      previewTimer = null;
    }
    inputLocked = false;
  };

  const applyResultView = (view) => {
    if (!view) return;
    if ('panelCell' in view) panelCell = view.panelCell;
    if ('pendingTarget' in view) pendingTarget = view.pendingTarget;
    if ('selectedCell' in view) selectedCell = view.selectedCell;
  };

  /* Фиксирует итог действия в партии. Если у хода есть превью-кадры (токен
   * уходит с клетки из-за её эффекта), сначала показывает их по 500 мс
   * с заблокированным вводом, а затем итог. Сохранение получает сразу итог,
   * не промежуточные кадры. */
  const commitStateResult = (finalState, view = null, previews = []) => {
    const changed = finalState !== state;
    if (previews.length === 0) {
      state = finalState;
      applyResultView(view);
      if (changed) saveGame(state);
      rerender();
      return;
    }
    panelCell = null;
    pendingTarget = null;
    selectedCell = null;
    saveGame(finalState);
    inputLocked = true;
    state = previews[0];
    rerender();
    let index = 1;
    const showNext = () => {
      previewTimer = null;
      if (index < previews.length) {
        state = previews[index];
        index += 1;
        rerender();
        previewTimer = window.setTimeout(showNext, CELL_EFFECT_MOVE_DELAY_MS);
        return;
      }
      inputLocked = false;
      state = finalState;
      applyResultView(view);
      rerender();
    };
    previewTimer = window.setTimeout(showNext, CELL_EFFECT_MOVE_DELAY_MS);
  };

  /* Применяет результат действия. Если ход открыл клетки с новыми подсказками,
   * поле остаётся в состоянии до хода, пока игрок не подтвердит все подсказки. */
  const playStateResult = (finalState, view = null) => {
    const hints = GameLogic.takeHints(finalState, settings.hintsEnabled);
    const previews = GameLogic.takePreviews(finalState);
    if (hints.length > 0) {
      pendingHints = { finalState, hints, index: 0, view, previews };
      hintShownKey = '';
      panelCell = null;
      pendingTarget = null;
      selectedCell = null;
      rerender();
      return;
    }
    commitStateResult(finalState, view, previews);
  };

  /* Очередь подсказок открытого хода: картинка или заглушка, название и
   * описание типа клетки. Для маяка добавляется предупреждение и своя кнопка. */
  const renderHintOverlay = () => {
    if (!pendingHints) {
      hintOverlay.hidden = true;
      hintShownKey = '';
      return;
    }
    const typeId = pendingHints.hints[pendingHints.index];
    const type = GameLogic.getCellType(typeId);
    if (!type) {
      hintOverlay.hidden = true;
      hintShownKey = '';
      return;
    }
    hintOverlay.hidden = false;
    const artState = ensureCellArt(type.art, rerender);
    const key = `${pendingHints.index}:${typeId}:${artState === true ? 'art' : 'glyph'}`;
    if (key === hintShownKey) return;
    hintShownKey = key;
    hintArt.textContent = '';
    hintArt.className = 'hint-art';
    hintArt.dataset.tone = type.tone;
    hintArt.style.removeProperty('--cell-face-image');
    hintArt.style.setProperty('--cell-rotation', '0deg');
    if (artState === true) {
      hintArt.classList.add('has-face-art');
      hintArt.style.setProperty('--cell-face-image', `url("${ASSETS.cell(type.art)}")`);
      const count = GameLogic.cellFaceCount(type);
      if (count != null) {
        const badge = document.createElement('span');
        badge.className = 'hint-face-count';
        badge.setAttribute('aria-hidden', 'true');
        badge.textContent = String(count);
        hintArt.appendChild(badge);
      }
    } else {
      const glyph = document.createElement('span');
      glyph.className = 'hint-glyph';
      glyph.dataset.len = String(type.symbol.length);
      glyph.setAttribute('aria-hidden', 'true');
      glyph.textContent = type.symbol;
      hintArt.appendChild(glyph);
    }
    hintTitle.textContent = type.name;
    hintText.textContent = type.description;
    const isLighthouse = typeId === 'lighthouse';
    hintWarning.hidden = !isLighthouse;
    hintOk.textContent = isLighthouse ? 'Я отвернулся' : 'Понятно';
  };

  /* Подтверждение подсказки: следующая из очереди или фиксация всего хода. */
  const confirmHint = () => {
    if (!pendingHints) return;
    pendingHints.index += 1;
    if (pendingHints.index < pendingHints.hints.length) {
      hintShownKey = '';
      rerender();
      return;
    }
    const { finalState, hints, view, previews } = pendingHints;
    pendingHints = null;
    hintShownKey = '';
    hintOverlay.hidden = true;
    const marked = GameLogic.markHintsSeen(finalState, hints);
    commitStateResult(marked, view, previews);
  };

  const rerender = () => {
    if (!state) return;
    const developerMode = GameLogic.isDeveloperMode(state);
    const devReveal = developerMode && settings.devReveal;
    const freeMove = developerMode && settings.devFreeMove && !state.pendingChoice && !pendingHints;
    render(
      state,
      board,
      panel,
      crewList,
      partyPanel,
      panelCell,
      pendingTarget,
      selectedCell,
      rerender,
      devReveal,
      freeMove,
    );
    renderNotice(state, noticeOverlay, noticeText);
    renderPeekOverlay(state);
    renderHintOverlay();
    renderResults(state, resultsOverlay, resultsOutcome, resultsList);
    devRevealButton.hidden = !developerMode;
    devRevealButton.setAttribute('aria-checked', String(devReveal));
    devFreeMoveButton.hidden = !developerMode;
    devFreeMoveButton.setAttribute('aria-checked', String(developerMode && settings.devFreeMove));
    devResetButton.hidden = !developerMode;
    hintsToggle.hidden = false;
    hintsToggle.setAttribute('aria-checked', String(settings.hintsEnabled));
  };

  const clearPeekTimer = () => {
    if (peekTimerId != null) {
      window.clearInterval(peekTimerId);
      peekTimerId = null;
    }
  };

  const cancelPeekOverlay = () => {
    clearPeekTimer();
    peekOverlay.hidden = true;
    peekOverlayShown = false;
  };

  const finishPeekContinue = () => {
    if (!state) return;
    const next = GameLogic.continuePendingChoice(state);
    if (next === state) return;
    clearPeekTimer();
    playStateResult(next, { panelCell: null, pendingTarget: null, selectedCell: null });
  };

  /* Оверлей последнего подсмотра: не закрывается кликом по фону, только
   * кнопкой «Продолжить» или по истечении 10 секунд. */
  const renderPeekOverlay = (current) => {
    const pending = current && current.pendingChoice;
    const active = Boolean(pending && pending.kind === 'lighthouse' && pending.awaitingContinue);
    if (!active) {
      if (!peekOverlay.hidden || peekOverlayShown) cancelPeekOverlay();
      return;
    }
    if (peekOverlayShown) return;
    peekOverlayShown = true;
    peekOverlay.hidden = false;
    peekText.textContent = 'Посмотрите подсмотренную клетку в правой панели.';
    peekSecondsLeft = PEEK_CONTINUE_SECONDS;
    peekTimer.textContent = `${peekSecondsLeft} с`;
    clearPeekTimer();
    peekTimerId = window.setInterval(() => {
      peekSecondsLeft -= 1;
      if (peekSecondsLeft <= 0) {
        finishPeekContinue();
        return;
      }
      peekTimer.textContent = `${peekSecondsLeft} с`;
    }, 1000);
  };

  const setStartStep = (step) => {
    startOverlay.querySelectorAll('.start-step').forEach((section) => {
      section.hidden = section.dataset.step !== step;
    });
    if (startMessage) startMessage.hidden = true;
  };
  const showStartOverlay = (step = 'mode') => {
    setStartStep(step);
    startOverlay.hidden = false;
  };
  const hideStartOverlay = () => {
    startOverlay.hidden = true;
  };

  const startNewGame = (options) => {
    cancelPreviewPlayback();
    cancelPeekOverlay();
    pendingHints = null;
    hintShownKey = '';
    hintOverlay.hidden = true;
    state = GameLogic.createInitialState(options);
    panelCell = null;
    pendingTarget = null;
    selectedCell = null;
    saveGame(state);
    hideStartOverlay();
    rerender();
  };

  const resetToSetup = () => {
    cancelPreviewPlayback();
    cancelPeekOverlay();
    clearSavedGame();
    pendingHints = null;
    hintShownKey = '';
    hintOverlay.hidden = true;
    devRevealButton.hidden = true;
    devRevealButton.setAttribute('aria-checked', 'false');
    devFreeMoveButton.hidden = true;
    devFreeMoveButton.setAttribute('aria-checked', 'false');
    devResetButton.hidden = true;
    hintsToggle.hidden = false;
    hintsToggle.setAttribute('aria-checked', String(settings.hintsEnabled));
    state = null;
    panelCell = null;
    pendingTarget = null;
    selectedCell = null;
    clearBoardView(board, panel, crewList, partyPanel);
    renderNotice(null, noticeOverlay, noticeText);
    renderResults(null, resultsOverlay, resultsOutcome, resultsList);
    showStartOverlay('mode');
  };

  const dismissNotice = () => {
    if (!state) return;
    if (noticeGuardTimer != null) return;
    const next = GameLogic.dismissNotice(state);
    if (next === state) return;
    state = next;
    rerender();
  };

  if (state) {
    hideStartOverlay();
    rerender();
  } else {
    clearBoardView(board, panel, crewList, partyPanel);
    hintsToggle.hidden = false;
    hintsToggle.setAttribute('aria-checked', String(settings.hintsEnabled));
    showStartOverlay('mode');
  }

  startOverlay.addEventListener('click', (event) => {
    const button = event.target.closest('[data-action]');
    if (!button) return;
    const action = button.dataset.action;
    if (action === 'local') {
      setStartStep('players');
      return;
    }
    if (action === 'network') {
      if (startMessage) startMessage.hidden = false;
      return;
    }
    if (action === 'back') {
      setStartStep('mode');
      return;
    }
    if (action === 'start-2') {
      startNewGame({ playerCount: 2 });
      return;
    }
    if (action === 'start-3') {
      startNewGame({ playerCount: 3 });
      return;
    }
    if (action === 'start-4') {
      startNewGame({ playerCount: 4 });
      return;
    }
    if (action === 'start-dev') {
      startNewGame({ playerCount: 1, developerMode: true });
    }
  });

  newGameButton.addEventListener('click', () => {
    if (pendingHints) return;
    resetToSetup();
  });
  resultsNewGame.addEventListener('click', (event) => {
    event.stopPropagation();
    resetToSetup();
  });
  resultsOverlay.addEventListener('click', (event) => {
    event.stopPropagation();
  });
  devRevealButton.addEventListener('click', (event) => {
    event.stopPropagation();
    if (!state || inputLocked || pendingHints || !GameLogic.isDeveloperMode(state)) return;
    settings.devReveal = !settings.devReveal;
    saveSettings(settings);
    pendingTarget = null;
    rerender();
  });
  devFreeMoveButton.addEventListener('click', (event) => {
    event.stopPropagation();
    if (!state || inputLocked || pendingHints || !GameLogic.isDeveloperMode(state)) return;
    settings.devFreeMove = !settings.devFreeMove;
    saveSettings(settings);
    pendingTarget = null;
    rerender();
  });
  devResetButton.addEventListener('click', (event) => {
    event.stopPropagation();
    if (!state || inputLocked || pendingHints || state.pendingChoice
      || !GameLogic.isDeveloperMode(state)) return;
    const next = GameLogic.resetUsed(state);
    if (next === state) return;
    playStateResult(next, { pendingTarget: null });
  });
  hintsToggle.addEventListener('click', (event) => {
    event.stopPropagation();
    if (pendingHints) return;
    settings.hintsEnabled = !settings.hintsEnabled;
    saveSettings(settings);
    hintsToggle.setAttribute('aria-checked', String(settings.hintsEnabled));
    rerender();
  });
  hintOk.addEventListener('click', (event) => {
    event.stopPropagation();
    confirmHint();
  });
  hintOverlay.addEventListener('click', (event) => {
    event.stopPropagation();
  });
  noticeOk.addEventListener('click', (event) => {
    event.stopPropagation();
    dismissNotice();
  });
  noticeOverlay.addEventListener('click', (event) => {
    if (event.target !== noticeOverlay) return;
    event.stopPropagation();
    dismissNotice();
  });
  peekContinue.addEventListener('click', (event) => {
    event.stopPropagation();
    if (!state || inputLocked || pendingHints) return;
    finishPeekContinue();
  });
  peekOverlay.addEventListener('click', (event) => {
    event.stopPropagation();
  });

  boardStage.addEventListener('click', (event) => {
    if (!state || state.gameOver || inputLocked || pendingHints) return;
    event.stopPropagation();
    const previous = state;
    const freeMoveActive = GameLogic.isDeveloperMode(state)
      && settings.devFreeMove && !state.pendingChoice;
    if (state.pendingChoice) {
      const pending = state.pendingChoice;
      const optionElement = event.target.closest('.cell, .water-cell, .ship');
      if (!optionElement) return;
      let px;
      let py;
      if (optionElement.classList.contains('ship')) {
        const ship = GameLogic.getShipById(state, Number(optionElement.dataset.shipId));
        if (!ship) return;
        px = ship.x;
        py = ship.y;
      } else {
        px = Number(optionElement.dataset.x);
        py = Number(optionElement.dataset.y);
      }
      if (!pending.options.some((option) => option.x === px && option.y === py)) return;
      const next = GameLogic.applyPendingChoice(state, px, py);
      if (next === previous) return;
      const hideFinishedPeek = pending.kind === 'lighthouse' && !next.pendingChoice;
      playStateResult(next, {
        panelCell: null,
        pendingTarget: null,
        selectedCell: hideFinishedPeek ? null : { x: px, y: py },
      });
      return;
    }
    const shipMoveTarget = event.target.closest('.ship-move-target');
    if (shipMoveTarget) {
      const x = Number(shipMoveTarget.dataset.x);
      const y = Number(shipMoveTarget.dataset.y);
      const shipId = Number(shipMoveTarget.dataset.shipId);
      if (pendingTarget && pendingTarget.type === 'shipMove'
        && pendingTarget.shipId === shipId && pendingTarget.x === x && pendingTarget.y === y) {
        const next = GameLogic.applyShipMove(state, x, y);
        playStateResult(next, { panelCell: null, pendingTarget: null, selectedCell: null });
      } else {
        pendingTarget = { type: 'shipMove', shipId, x, y };
        panelCell = null;
        selectedCell = null;
        rerender();
      }
      return;
    }

    const shipElement = event.target.closest('.ship');
    let x;
    let y;
    if (shipElement) {
      const shipId = Number(shipElement.dataset.shipId);
      const ship = GameLogic.getShipById(state, shipId);
      const activePlayer = state.players[state.activePlayerIndex];
      const freeShipTarget = Boolean(freeMoveActive && ship && activePlayer
        && state.selectedTokenId != null)
        && GameLogic._isAllied(ship.ownerId, activePlayer.id)
        && GameLogic.isMoveValid(state, ship.x, ship.y, { freeMove: true });
      const collisionTarget = !freeMoveActive && !freeShipTarget && Boolean(ship && activePlayer)
        && !GameLogic._isAllied(ship.ownerId, activePlayer.id)
        && GameLogic.isMoveValid(state, ship.x, ship.y);
      if (collisionTarget || freeShipTarget) {
        x = ship.x;
        y = ship.y;
      } else {
        const result = handleShipClick(state, shipId, pendingTarget);
        playStateResult(result.state, {
          panelCell: result.panelCell,
          pendingTarget: result.pendingTarget,
          selectedCell: result.selectedCell,
        });
        return;
      }
    } else {
      const cellElement = event.target.closest('.cell, .water-cell');
      if (!cellElement) return;
      x = Number(cellElement.dataset.x);
      y = Number(cellElement.dataset.y);
    }
    const result = handleCellClick(state, x, y, panelCell, pendingTarget, freeMoveActive);
    if (result.state === state) {
      state = result.state;
      panelCell = result.panelCell;
      pendingTarget = result.pendingTarget;
      selectedCell = result.selectedCell;
      rerender();
      return;
    }
    playStateResult(result.state, {
      panelCell: result.panelCell,
      pendingTarget: result.pendingTarget,
      selectedCell: result.selectedCell,
    });
  });

  panel.addEventListener('click', (event) => {
    if (!state || state.gameOver || inputLocked || pendingHints) return;
    const avatar = event.target.closest('.panel-avatar');
    if (!avatar) return;
    const tokenId = Number(avatar.dataset.tokenId);
    const next = GameLogic.selectToken(state, tokenId);
    // Смена выбранного токена сбрасывает подсвеченную цель: её валидность могла измениться.
    const view = {
      panelCell,
      pendingTarget: null,
      selectedCell: panelCell && typeof panelCell.x === 'number'
        ? { x: panelCell.x, y: panelCell.y }
        : null,
    };
    if (next === state) {
      pendingTarget = view.pendingTarget;
      selectedCell = view.selectedCell;
      rerender();
      return;
    }
    playStateResult(next, view);
  });

  partyPanel.addEventListener('click', (event) => {
    if (!state || state.gameOver || inputLocked || pendingHints) return;
    const reviveButton = event.target.closest('[data-revive-token-id]');
    if (reviveButton) {
      event.stopPropagation();
      const next = GameLogic.revivePirate(state, Number(reviveButton.dataset.reviveTokenId));
      if (next === state) return;
      playStateResult(next, { pendingTarget: null });
      return;
    }
    const button = event.target.closest('[data-cargo-action]');
    if (!button) return;
    event.stopPropagation();
    const tokenId = Number(button.dataset.tokenId);
    const action = button.dataset.cargoAction;
    let next = state;
    if (action === 'take-coin') {
      next = GameLogic.takeCargo(state, 'coin', tokenId);
    } else if (action === 'take-crown') {
      next = GameLogic.takeCargo(state, 'crown', tokenId);
    } else if (action === 'drop') {
      next = GameLogic.dropCargo(state, tokenId);
    } else if (action === 'use-airplane') {
      next = GameLogic.useAirplane(state, tokenId);
    } else if (action === 'use-rum') {
      next = GameLogic.useRum(state, tokenId);
    } else if (action === 'give-rum') {
      next = GameLogic.giveRum(state, tokenId);
    } else if (action === 'swear') {
      next = GameLogic.swear(state, tokenId);
    } else if (action === 'advance') {
      next = GameLogic.advance(state, tokenId);
    }
    if (next === state) return;
    playStateResult(next, { pendingTarget: null });
  });

  // Клик за пределами поля и панели снимает подсветку цели, выбор сохраняется.
  document.addEventListener('click', (event) => {
    if (!state || state.gameOver || inputLocked || pendingHints) return;
    if (event.target.closest('.board-stage') || event.target.closest('#crew-panel')) return;
    if (!pendingTarget) return;
    pendingTarget = null;
    rerender();
  });

  window.addEventListener('resize', () => {
    if (state) rerender();
  });
}

if (typeof module !== 'undefined' && module.exports) {
  module.exports = { GameLogic };
}

if (typeof window !== 'undefined') {
  window.GameLogic = GameLogic;
  initGame();
}
