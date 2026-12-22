from collections import Counter, deque, namedtuple
from copy import deepcopy
from dataclasses import dataclass
import heapq
import re
from z3 import Or, Real, Solver, sat, unsat
from scipy.optimize import linear_sum_assignment
import math


class DustyShed:
    def __init__(self):
        self.sol1 = None
        self.sol2 = None
        self.items = None

    def read_file(self):
        with open("puzzles/day1", "r") as f:
            self.items = f.read()

    def three_most_common(self):
        self.read_file()
        counter = Counter(self.items.split())
        top_3 = counter.most_common(3)
        self.sol1 = math.prod(int(id) for id, _ in top_3)

    def three_least_common(self):
        self.read_file()
        counter = Counter(self.items.split())
        n = 3
        bottom_3 = counter.most_common()[:-n -1 :-1]
        self.sol2 = math.prod(int(id) for id, _ in bottom_3)


class FulminatingFarmland:
    def __init__(self):
        self.total_distance = None
        self.rearanged_distance = None
        self.waypoints = None

    def read_file(self):
        with open("puzzles/day2", "r") as f:
            self.waypoints = f.read()

    def calculate_distance(self, waypoints):
        r = 0
        o = 1
        y = 2
        g = 3
        b = 4
        v = 5
        current_pos = r
        distance = 0
        for instruction in waypoints:
            if instruction == 'r':
                distance += 6 - (current_pos - r) % 6
                current_pos = r
            elif instruction == 'o':
                distance += 6 - (current_pos - o) % 6
                current_pos = o
            elif instruction == 'y':
                distance += 6 - (current_pos - y) % 6
                current_pos = y
            elif instruction == 'g':
                distance += 6 - (current_pos - g) % 6
                current_pos = g
            elif instruction == 'b':
                distance += 6 - (current_pos - b) % 6
                current_pos = b
            elif instruction == 'v':
                distance += 6 - (current_pos - v) % 6
                current_pos = v
        return distance

    def measure_unrearanged_travel_distance(self):
        self.total_distance = 0
        self.read_file()
        self.total_distance = self.calculate_distance(self.waypoints)

    def measure_rearanged_travel_distance(self):
        self.read_file()
        distances = {'r': 6, 'o': 1, 'y': 2, 'g': 3, 'b': 4, 'v': 5}
        rearanging = sorted(self.waypoints, key=lambda x: distances[x], reverse=True)
        self.rearanged_distance = self.calculate_distance(rearanging)


class FoggyForest:
    def __init__(self):
        self.visibility = None
        self.num_squares = 0
        self.rotated_num_squares = 0

    def read_file(self):
        with open("puzzles/day3", "r") as f:
            self.fog_data = f.read().splitlines()

    def calculate_squares(self):
        self.read_file()
        x = len(self.fog_data)
        y = len(self.fog_data[0])
        for i in range(x):
            for j in range(y):
                if self.fog_data[i][j] == '#':
                    max_d_x = x - i
                    max_d_y = y - j
                    max_d = min(max_d_x, max_d_y)
                    for d in range(1, max_d):
                        if self.fog_data[i + d][j] == '#' and self.fog_data[i][j + d] == '#' and self.fog_data[i + d][j + d] == '#':
                            self.num_squares += 1

    def calculate_rotated_squares(self):
        self.read_file()
        x = len(self.fog_data)
        y = len(self.fog_data[0])

        points = [
            (r, c)
            for r in range(x)
            for c in range(y)
            if self.fog_data[r][c] == '#'
        ]

        seen_squares = set()
        n = len(points)

        for i in range(n):
            r1, c1 = points[i]
            for j in range(i + 1, n):
                r2, c2 = points[j]

                dr = r2 - r1
                dc = c2 - c1

                for pr, pc in ((-dc, dr), (dc, -dr)):
                    r3, c3 = r1 + pr, c1 + pc
                    r4, c4 = r2 + pr, c2 + pc
                    if 0 <= r3 < x and 0 <= c3 < y and 0 <= r4 < x and 0 <= c4 < y:
                        if self.fog_data[r3][c3] == '#' and self.fog_data[r4][c4] == '#':
                            square = tuple(sorted([(r1, c1), (r2, c2), (r3, c3), (r4, c4)]))
                            if square not in seen_squares:
                                seen_squares.add(square)
                                self.rotated_num_squares += 1


class PeriliousPier:
    def __init__(self):
        self.barcodes = None
        self.number_of_instructions = 0
        self.single_instruction = 0

    def read_file(self):
        with open("puzzles/day4", "r") as f:
            self.barcodes = f.read().splitlines()

    def calculate_number_of_instructions(self):
        self.read_file()
        minimums = []

        for line in self.barcodes:
            barc = line.strip()
            N = len(barc)
            if N == 0:
                continue

            for L in range(1, N + 1):
                bucket = {}
                conflict = False

                for i, c in enumerate(barc):
                    if c == '?':
                        continue
                    r = i % L
                    if r not in bucket:
                        bucket[r] = c
                    elif bucket[r] != c:
                        conflict = True
                        break

                if not conflict:
                    minimums.append(L)
                    break

        self.number_of_instructions = sum(minimums)

    def single_instruction_count(self):
        barcode = ''.join(self.barcodes)
        N = len(barcode)

        for L in range(1, N + 1):
            bucket = {}
            conflict = False

            for i, c in enumerate(barcode):
                if c == '?':
                    continue
                r = i % L
                if r not in bucket:
                    bucket[r] = c
                elif bucket[r] != c:
                    conflict = True
                    break

            if not conflict:
                self.single_instruction = L
                break


class RhytmicFactory:
    def __init__(self):
        self.available_buttons = None
        self.sum_three_presses = 0
        self.sum_of_any_number_of_presses = 0

    def read_input(self):
        with open("puzzles/day5", "r") as f:
            self.available_buttons = f.read()

    def apply_operation(self, num: int, op: str) -> int:
        match op:
            case '[2]':
                if num == 0:
                    return 2
                return int(str(num) + '2')
            case '[9]':
                if num == 0:
                    return 9
                return int(str(num) + '9')
            case '[bksp]':
                if num == 0:
                    return 0
                return int(str(num)[:-1]) if len(str(num)) > 1 else 0
            case '[0->4]':
                if num == 0:
                    return 4
                nums: list[str] = list(str(num))
                for i, n in enumerate(nums):
                    if n == '0':
                        nums[i] = '4'
                num = int(''.join(nums))
                return num
            case '[*9]':
                return int(num) * 9
            case '[/2]':
                return int(num) // 2
            case '[oct]':
                return int(oct(num)[2:])
            case '[*6]':
                return num * 6
            case '[1->9]':
                nums: list[str] = list(str(num))
                for i, n in enumerate(nums):
                    if n == '1':
                        nums[i] = '9'
                num = int(''.join(nums))
                return num
            case _:
                return 0

    def calculate_sum_three_presses(self):
        self.read_input()
        depth = 3
        numbers = {0}
        operation_list = self.available_buttons.split(' ')
        print(operation_list)
        for _ in range(1, depth + 1):
            operation_results = set()
            for op in operation_list:
                for num in list(numbers):
                    result = self.apply_operation(num, op)
                    print(f"Applying operation {op} to {num} gives {result}")
                    operation_results.add(result)
            numbers.update(operation_results)
        self.sum_three_presses = sum(numbers)

    def calculate_sum_any_number_of_presses(self):
        self.read_input()
        prev_numbers = set()
        numbers = {0}
        operation_list = self.available_buttons.split(' ')
        while numbers != prev_numbers:
            prev_numbers = numbers.copy()
            operation_results = set()
            for op in operation_list:
                for num in list(numbers):
                    result = self.apply_operation(num, op)
                    if len(str(result)) > 4:
                        continue
                    operation_results.add(result)
            numbers.update(operation_results)
        self.sum_of_any_number_of_presses = sum(numbers)


class GraphNode:
    def __init__(self, value: int):
        self.value = value
        self.adj: list[GraphNode] = []
        self.coords_2026 = None


class ObscuredAirfield:
    ORIENTATION_ANCHORS = {
        1: (47, 30),
        2: (29, 59),
        3: (56, 35),
    }
    TARGET_LIGHT = 2026

    def __init__(self):
        self.manual = None
        self.middle_number = None
        self.coords_2026 = None
        self.graph: dict[int, GraphNode] = {}
        self.grid_coords: dict[int, tuple[int, int]] = {}

    def read_input(self):
        with open("puzzles/day6") as f:
            self.manual = f.read().splitlines()

    def build_graph(self):
        if self.graph:
            return

        self.read_input()
        for line in self.manual:
            value_str, neighbors_str = line.split('-')
            value = int(value_str)
            neighbors = neighbors_str.split(',')

            if value not in self.graph:
                self.graph[value] = GraphNode(value)

            for n in neighbors:
                n_val = int(n)
                if n_val not in self.graph:
                    self.graph[n_val] = GraphNode(n_val)

                if self.graph[n_val] not in self.graph[value].adj:
                    self.graph[value].adj.append(self.graph[n_val])

                if self.graph[value] not in self.graph[n_val].adj:
                    self.graph[n_val].adj.append(self.graph[value])

    def _bfs_distances(self, start: int) -> dict[int, int]:
        queue = deque([start])
        distances = {start: 0}

        while queue:
            node = queue.popleft()
            for neighbor in self.graph[node].adj:
                n_val = neighbor.value
                if n_val not in distances:
                    distances[n_val] = distances[node] + 1
                    queue.append(n_val)

        return distances

    def _build_grid_coordinates(self):
        if self.grid_coords:
            return self.grid_coords

        self.build_graph()
        corners = [node_id for node_id, node in self.graph.items() if len(node.adj) == 2]
        if len(corners) != 4:
            raise ValueError("Expected exactly 4 corner lights.")

        origin = min(corners)
        dist_origin = self._bfs_distances(origin)
        side_length = min(dist_origin[corner] for corner in corners if corner != origin)
        axis_corners = sorted(corner for corner in corners if dist_origin[corner] == side_length)
        if len(axis_corners) != 2:
            raise ValueError("Could not determine two adjacent corner lights.")

        dist_x = self._bfs_distances(axis_corners[0])
        dist_y = self._bfs_distances(axis_corners[1])

        for node_id in self.graph:
            x_twice = dist_origin[node_id] - dist_x[node_id] + side_length
            y_twice = dist_origin[node_id] - dist_y[node_id] + side_length

            if x_twice % 2 != 0 or y_twice % 2 != 0:
                raise ValueError(f"Node {node_id} does not map to integer grid coordinates.")

            self.grid_coords[node_id] = (x_twice // 2, y_twice // 2)

        return self.grid_coords

    def find_middle_number(self):
        coords = self._build_grid_coordinates()
        n = math.isqrt(len(self.graph))
        if n * n != len(self.graph):
            raise ValueError("Graph does not form a square grid.")
        if n % 2 == 0:
            raise ValueError("Grid has no single middle light.")

        middle = n // 2
        for node_id, (x, y) in coords.items():
            if x == middle and y == middle:
                self.middle_number = node_id
                return

        raise ValueError("Middle light was not found.")

    def _build_world_converter(self):
        coords = self._build_grid_coordinates()
        required_ids = (1, 2, 3)
        if any(node_id not in coords for node_id in required_ids):
            raise ValueError("Missing one of anchor lights: 1, 2, 3.")

        transformations = (
            ((1, 0), (0, 1)),
            ((1, 0), (0, -1)),
            ((-1, 0), (0, 1)),
            ((-1, 0), (0, -1)),
            ((0, 1), (1, 0)),
            ((0, 1), (-1, 0)),
            ((0, -1), (1, 0)),
            ((0, -1), (-1, 0)),
        )

        def apply_transform(point: tuple[int, int], matrix: tuple[tuple[int, int], tuple[int, int]]):
            x, y = point
            (a, b), (c, d) = matrix
            return a * x + b * y, c * x + d * y

        local_1 = coords[1]
        world_1 = self.ORIENTATION_ANCHORS[1]

        for matrix in transformations:
            tx1, ty1 = apply_transform(local_1, matrix)
            shift_x = world_1[0] - tx1
            shift_y = world_1[1] - ty1

            match_anchors = True
            for anchor_id in (2, 3):
                tx, ty = apply_transform(coords[anchor_id], matrix)
                wx, wy = tx + shift_x, ty + shift_y
                if (wx, wy) != self.ORIENTATION_ANCHORS[anchor_id]:
                    match_anchors = False
                    break

            if not match_anchors:
                continue

            def to_world(node_id: int):
                if node_id not in coords:
                    raise ValueError(f"Light {node_id} was not found in the graph.")
                tx, ty = apply_transform(coords[node_id], matrix)
                return tx + shift_x, ty + shift_y

            return to_world

        raise ValueError("Could not determine grid orientation from lights 1, 2, 3.")

    def find_coords_for_2026(self):
        to_world = self._build_world_converter()
        self.coords_2026 = to_world(self.TARGET_LIGHT)


Location = namedtuple("Location", "x y")


class MoveOperation:
    def __init__(self):
        self.node = None
        self.num_position = None
        self.node_position = None
        self.dependency = None
        self.from_pos = None
        self.known_position = None


class LavaFlows:
    def __init__(self, filepath="puzzles/day7"):
        self.filepath = filepath
        self.shovel_coords = None
        self.x_coords = None
        self.plan = []

    def read_plan(self):
        self.plan = []
        with open(self.filepath, "r") as f:
            lines = f.read().splitlines()

        for line in lines:
            if not line.strip():
                continue
            inst, dep = line.split(" is", 1)
            inst = inst.strip()

            if "at" in dep:
                x, y = dep.split("at", 1)[1].split(",")
                move_op = MoveOperation()
                move_op.node = inst
                move_op.num_position = (int(x), int(y))
                move_op.dependency = "at"
                self.plan.append(move_op)
            elif "between" in dep:
                point_a, point_b = dep.split("between", 1)[1].split("and")
                move_op = MoveOperation()
                move_op.node = inst
                move_op.node_position = (point_a.strip(), point_b.strip())
                move_op.dependency = "between"
                self.plan.append(move_op)
            elif "from" in dep:
                offset, src = dep.split("from", 1)
                x, y = offset.split(",")
                move_op = MoveOperation()
                move_op.node = inst
                move_op.num_position = (int(x), int(y))
                move_op.dependency = "from"
                move_op.from_pos = src.strip()
                self.plan.append(move_op)

    def get_node(self, node_name):
        for move_op in self.plan:
            if move_op.node == node_name:
                return move_op
        return None

    def find_shovel_coords(self):
        if not self.plan:
            self.read_plan()
        shovel_start = self.get_node("SHOVEL")
        if shovel_start is None:
            return None

        resolved = {}
        visited = []
        open_positions = [(shovel_start, False)]

        while open_positions:
            current, expanded = open_positions.pop()
            if current is None:
                continue

            if current.node in resolved:
                continue

            if current.dependency == "at":
                resolved[current.node] = current.num_position
                visited.append(current)
                print(f'At node with "at" dependency: {current.node} -> {current.num_position}')

            elif not expanded:
                open_positions.append((current, True))
                if current.dependency == "from":
                    print(f'Moving from current node: {current.node}, to {current.from_pos}')
                    open_positions.append((self.get_node(current.from_pos), False))
                elif current.dependency == "between":
                    print(f'At the node with "between" dependency: {current.node}')
                    open_positions.append((self.get_node(current.node_position[1]), False))
                    open_positions.append((self.get_node(current.node_position[0]), False))

            else:
                if current.dependency == "from":
                    sx, sy = resolved[current.from_pos]
                    dx, dy = current.num_position
                    resolved[current.node] = (sx + dx, sy + dy)
                elif current.dependency == "between":
                    ax, ay = resolved[current.node_position[0]]
                    bx, by = resolved[current.node_position[1]]
                    resolved[current.node] = ((ax + bx) // 2, (ay + by) // 2)
                visited.append(current)

        self.shovel_coords = resolved.get("SHOVEL")
        return self.shovel_coords

    @staticmethod
    def _fmt_real(val):
        if val.is_int():
            return str(val.as_long())
        return str(val)

    def _collect_locations(self):
        names = set()
        for op in self.plan:
            if op.node:
                names.add(op.node)
            if op.dependency == "from" and op.from_pos:
                names.add(op.from_pos)
            elif op.dependency == "between" and op.node_position:
                names.update(op.node_position)
        return names

    def solve_instructions(self, target="X"):
        if not self.plan:
            self.read_plan()

        locations = self._collect_locations()
        location_var = {
            name: Location(Real(f"{name}_x"), Real(f"{name}_y"))
            for name in locations
        }

        s = Solver()

        for loc in location_var.values():
            s.add(loc.x >= 0, loc.y >= 0)

        for op in self.plan:
            loc = location_var[op.node]
            if op.dependency == "at":
                s.add(loc.x == op.num_position[0], loc.y == op.num_position[1])
            elif op.dependency == "from":
                src = location_var[op.from_pos]
                s.add(loc.x == src.x + op.num_position[0])
                s.add(loc.y == src.y + op.num_position[1])
            elif op.dependency == "between":
                a = location_var[op.node_position[0]]
                b = location_var[op.node_position[1]]
                s.add(2 * loc.x == a.x + b.x)
                s.add(2 * loc.y == a.y + b.y)

        if s.check() != sat:
            print("No solution found.")
            return None, False

        m = s.model()
        tx, ty = location_var[target].x, location_var[target].y
        vx = m.eval(tx)
        vy = m.eval(ty)

        s.push()
        s.add(Or(tx != vx, ty != vy))
        is_unique = (s.check() == unsat)
        s.pop()

        coord = f"{self._fmt_real(vx)},{self._fmt_real(vy)}"
        if target == "X":
            self.x_coords = coord
        return coord, is_unique


class WordPass:
    def __init__(self, filepath="puzzles/day8"):
        self.filepath = filepath
        self.password = None
        self.password_seed = None
        self.password_start = None
        self.password_length = None

    def read_plan(self):
        lines = None
        with open(self.filepath, "r") as f:
            lines = f.read().splitlines()
        self.password_seed = lines[0].split(": ")[1]
        self.password_start = int(lines[1].split(":")[1])
        self.password_length = int(lines[2].split(":")[1])

    def decode_password(self):
        N = 0
        string = self.password_seed

        while len(string) < self.password_start + self.password_length:
            suffix = reversed(string[N:(2*N) + 1])
            string += "".join(suffix)
            N += 1
        self.password = string[self.password_start - 1: (self.password_start + self.password_length) - 1]

    def letter_at(self, p: int) -> str:
        s = len(self.password_seed)

        while p >= s:
            t = p - s
            k = math.sqrt(8 * t + 1) - 1
            k = k // 2
            while (k > 1 and ((k - 1) * k) / 2 > t):
                k -= 1
            while ((k * (k + 1)) / 2 <= t):
                k += 1
            offset = t - (k * (k - 1)) // 2
            p = 2 * k - 2 - offset
        return self.password_seed[int(p)]

    def decode_long_password(self):
        self.password_start += 100_000_000_000_000
        self.password = "".join(self.letter_at(self.password_start - 1 + i) for i in range(self.password_length))


class MainboardTraces:
    DIRS: dict[str, tuple[int, int]] = {
        "N": (-1, 0),
        "S": (1, 0),
        "E": (0, 1),
        "W": (0, -1),
    }
    DIR_INDEX: dict[str, int] = {"N": 0, "S": 1, "E": 2, "W": 3}
    OPPOSITE: dict[str, str] = {"N": "S", "S": "N", "E": "W", "W": "E"}

    TILE_CONNECTIONS: dict[str, set[str]] = {
        "|": {"N", "S"},
        "-": {"E", "W"},
        "F": {"S", "E"},
        "7": {"S", "W"},
        "L": {"N", "E"},
        "J": {"N", "W"},
    }
    CONNECTIONS_TO_TILE: dict[frozenset[str], str] = {
        frozenset(v): k for k, v in TILE_CONNECTIONS.items()
    }
    BASE_PRINT_TIME: dict[str, int] = {
        "|": 2,
        "-": 3,
        "F": 5,
        "7": 7,
        "L": 11,
        "J": 13,
    }

    def __init__(self, filepath: str = "puzzles/day9"):
        self.filepath = filepath
        self.lines: list[str] = []
        self.kinds: list[list[str]] = []
        self.sides: list[list[list[bool | None]]] = []
        self.active_cells: list[tuple[int, int]] = []
        self.part1_board: list[str] = []
        self.part1_time: int | None = None
        self.part2_board: list[str] = []
        self.part2_time: int | None = None

    def read_board(self) -> None:
        with open(self.filepath, "r", encoding="utf-8") as f:
            self.lines = [line.strip() for line in f.read().splitlines() if line.strip()]
        self.kinds, self.sides = self._build_state(self.lines)
        self.active_cells = [
            (r, c)
            for r, row in enumerate(self.kinds)
            for c, ch in enumerate(row)
            if ch != "#"
        ]

    def _build_state(
        self, lines: list[str]
    ) -> tuple[list[list[str]], list[list[list[bool | None]]]]:
        rows, cols = len(lines), len(lines[0])
        kinds = [list(line) for line in lines]
        sides: list[list[list[bool | None]]] = [
            [[None, None, None, None] for _ in range(cols)] for _ in range(rows)
        ]

        for r in range(rows):
            for c in range(cols):
                ch = kinds[r][c]
                for d, (dr, dc) in self.DIRS.items():
                    idx = self.DIR_INDEX[d]
                    nr, nc = r + dr, c + dc
                    if (
                        ch == "#"
                        or not (0 <= nr < rows and 0 <= nc < cols)
                        or kinds[nr][nc] == "#"
                    ):
                        sides[r][c][idx] = False
                    elif ch in self.TILE_CONNECTIONS:
                        sides[r][c][idx] = d in self.TILE_CONNECTIONS[ch]
        return kinds, sides

    @staticmethod
    def _clone_state(
        kinds: list[list[str]], sides: list[list[list[bool | None]]]
    ) -> tuple[list[list[str]], list[list[list[bool | None]]]]:
        k_copy = [row[:] for row in kinds]
        s_copy = [[cell[:] for cell in row] for row in sides]
        return k_copy, s_copy

    def _propagate(
        self, kinds: list[list[str]], sides: list[list[list[bool | None]]]
    ) -> bool:
        rows, cols = len(kinds), len(kinds[0])
        changed = True

        while changed:
            changed = False
            for r in range(rows):
                for c in range(cols):
                    ch = kinds[r][c]
                    if ch == "#":
                        continue

                    cell_sides = sides[r][c]

                    if ch in self.TILE_CONNECTIONS:
                        expected = self.TILE_CONNECTIONS[ch]
                        for d, idx in self.DIR_INDEX.items():
                            target = d in expected
                            cur = cell_sides[idx]
                            if cur is None:
                                cell_sides[idx] = target
                                changed = True
                            elif cur != target:
                                return False

                    open_count = 0
                    closed_count = 0
                    for v in cell_sides:
                        if v is True:
                            open_count += 1
                        elif v is False:
                            closed_count += 1

                    if open_count > 2 or closed_count > 2:
                        return False

                    if open_count == 2:
                        for i in range(4):
                            if cell_sides[i] is None:
                                cell_sides[i] = False
                                changed = True
                    elif closed_count == 2:
                        for i in range(4):
                            if cell_sides[i] is None:
                                cell_sides[i] = True
                                changed = True

                    if ch == "." and all(v is not None for v in cell_sides):
                        active = frozenset(
                            d for d, idx in self.DIR_INDEX.items() if cell_sides[idx] is True
                        )
                        if active not in self.CONNECTIONS_TO_TILE:
                            return False
                        kinds[r][c] = self.CONNECTIONS_TO_TILE[active]
                        changed = True

                    for d, (dr, dc) in self.DIRS.items():
                        nr, nc = r + dr, c + dc
                        if not (0 <= nr < rows and 0 <= nc < cols):
                            continue
                        if kinds[nr][nc] == "#":
                            continue

                        idx = self.DIR_INDEX[d]
                        opp_idx = self.DIR_INDEX[self.OPPOSITE[d]]
                        a = cell_sides[idx]
                        b = sides[nr][nc][opp_idx]

                        if a is not None and b is None:
                            sides[nr][nc][opp_idx] = a
                            changed = True
                        elif b is not None and a is None:
                            cell_sides[idx] = b
                            changed = True
                        elif a is not None and b is not None and a != b:
                            return False
        return True

    def _is_potentially_connected(
        self, kinds: list[list[str]], sides: list[list[list[bool | None]]]
    ) -> bool:
        if not self.active_cells:
            return True

        rows, cols = len(kinds), len(kinds[0])
        start = self.active_cells[0]
        visited = {start}
        queue = deque([start])

        while queue:
            r, c = queue.popleft()
            cell_sides = sides[r][c]
            for d, (dr, dc) in self.DIRS.items():
                idx = self.DIR_INDEX[d]
                if cell_sides[idx] is False:
                    continue
                nr, nc = r + dr, c + dc
                if not (0 <= nr < rows and 0 <= nc < cols):
                    continue
                if kinds[nr][nc] == "#":
                    continue
                opp_idx = self.DIR_INDEX[self.OPPOSITE[d]]
                if sides[nr][nc][opp_idx] is False:
                    continue
                nxt = (nr, nc)
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append(nxt)

        return len(visited) == len(self.active_cells)

    def _has_premature_cycle(
        self, kinds: list[list[str]], sides: list[list[list[bool | None]]]
    ) -> bool:
        total_active = len(self.active_cells)
        if total_active == 0:
            return False

        parent = {pos: pos for pos in self.active_cells}
        size = {pos: 1 for pos in self.active_cells}

        def find(x: tuple[int, int]) -> tuple[int, int]:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(a: tuple[int, int], b: tuple[int, int]) -> bool:
            ra, rb = find(a), find(b)
            if ra == rb:
                return False
            if size[ra] < size[rb]:
                ra, rb = rb, ra
            parent[rb] = ra
            size[ra] += size[rb]
            return True

        rows, cols = len(kinds), len(kinds[0])
        e_idx = self.DIR_INDEX["E"]
        s_idx = self.DIR_INDEX["S"]

        for r, c in self.active_cells:
            cell_sides = sides[r][c]
            if cell_sides[e_idx] is True and c + 1 < cols and kinds[r][c + 1] != "#":
                if not union((r, c), (r, c + 1)):
                    if size[find((r, c))] != total_active:
                        return True
            if cell_sides[s_idx] is True and r + 1 < rows and kinds[r + 1][c] != "#":
                if not union((r, c), (r + 1, c)):
                    if size[find((r, c))] != total_active:
                        return True
        return False

    def _is_valid_single_loop(
        self, kinds: list[list[str]], sides: list[list[list[bool | None]]]
    ) -> bool:
        if not self.active_cells:
            return True

        visited = set()
        queue = deque([self.active_cells[0]])
        visited.add(self.active_cells[0])

        while queue:
            r, c = queue.popleft()
            cell_sides = sides[r][c]
            deg = sum(1 for v in cell_sides if v is True)
            if deg != 2:
                return False
            for d, (dr, dc) in self.DIRS.items():
                if cell_sides[self.DIR_INDEX[d]] is True:
                    nxt = (r + dr, c + dc)
                    if nxt not in visited:
                        visited.add(nxt)
                        queue.append(nxt)

        return len(visited) == len(self.active_cells)

    def _valid_shapes(self, cell_sides: list[bool | None]) -> list[str]:
        shapes: list[str] = []
        for shape, req in self.TILE_CONNECTIONS.items():
            ok = True
            for d, idx in self.DIR_INDEX.items():
                v = cell_sides[idx]
                if v is not None and v != (d in req):
                    ok = False
                    break
            if ok:
                shapes.append(shape)
        return shapes

    def _search_loop(
        self, kinds: list[list[str]], sides: list[list[list[bool | None]]]
    ) -> tuple[list[list[str]], list[list[list[bool | None]]]] | None:
        if not self._propagate(kinds, sides):
            return None
        if not self._is_potentially_connected(kinds, sides):
            return None
        if self._has_premature_cycle(kinds, sides):
            return None

        best_cell: tuple[int, int] | None = None
        best_options: list[str] | None = None

        for r, c in self.active_cells:
            if kinds[r][c] == ".":
                options = self._valid_shapes(sides[r][c])
                if not options:
                    return None
                if best_options is None or len(options) < len(best_options):
                    best_cell = (r, c)
                    best_options = options
                    if len(options) == 1:
                        break

        if best_cell is None:
            return (kinds, sides) if self._is_valid_single_loop(kinds, sides) else None

        r, c = best_cell
        for shape in best_options:
            k_next, s_next = self._clone_state(kinds, sides)
            k_next[r][c] = shape
            solved = self._search_loop(k_next, s_next)
            if solved is not None:
                return solved
        return None

    def _print_time(self, kinds: list[list[str]]) -> int:
        total = 0
        for r, row in enumerate(kinds):
            for c, ch in enumerate(row):
                if ch in self.BASE_PRINT_TIME:
                    total += self.BASE_PRINT_TIME[ch] * (1 + r + 1000 * c)
        return total

    def solve_part1(self) -> int:
        kinds, sides = self._clone_state(self.kinds, self.sides)
        self._propagate(kinds, sides)
        self.part1_board = ["".join(row) for row in kinds]
        self.part1_time = self._print_time(kinds)
        return self.part1_time

    def solve_part2(self) -> int:
        kinds, sides = self._clone_state(self.kinds, self.sides)
        solved = self._search_loop(kinds, sides)
        solved_kinds, _ = solved
        self.part2_board = ["".join(row) for row in solved_kinds]
        self.part2_time = self._print_time(solved_kinds)
        return self.part2_time


class IcyExpanse:
    def __init__ (self):
        self.regions = []
        self.min_cost = 0
        self.broadcast_cost = 0

    def read_plan(self):
        with open("puzzles/day10") as f:
            self.regions = f.read().strip().split("\n\n")

    def bfs(self, grid, start, shelters):
        rows, cols = len(grid), len(grid[0])
        dist = {start: 0}
        queue = deque([start])

        while queue:
            r, c = queue.popleft()
            for dr, dc in [(-1, 0), (1, 0), (0, -1), (0, 1)]:
                nr, nc = r + dr, c + dc
                if 0 <= nr < rows and 0 <= nc < cols and grid[nr][nc] != '#' and (nr, nc) not in dist:
                    dist[(nr, nc)] = dist[(r, c)] + 1
                    queue.append((nr, nc))

        return [dist.get(s, float('inf')) for s in shelters]

    def solve_region(self, region_str):
        grid = [list(line) for line in region_str.strip().splitlines()]
        robots = []
        shelters = []

        for r, row in enumerate(grid):
            for c, ch in enumerate(row):
                if ch == '@':
                    robots.append((r, c))
                elif ch == 'S':
                    shelters.append((r, c))

        cost_matrix = [self.bfs(grid, robot, shelters) for robot in robots]

        row_ind, col_ind = linear_sum_assignment(cost_matrix)
        return sum(cost_matrix[r][c] for r, c in zip(row_ind, col_ind))

    def solve_all_regions(self):
        solution = [self.solve_region(region) for region in self.regions]
        self.min_cost = math.prod(solution)

    def precompute_shelter_dists(self, grid, shelters):
        rows, cols = len(grid), len(grid[0])
        dist = {}
        queue = deque()
        for s in shelters:
            dist[s] = 0
            queue.append(s)

        while queue:
            r, c = queue.popleft()
            for dr, dc in [(-1, 0), (1, 0), (0, -1), (0, 1)]:
                nr, nc = r + dr, c + dc
                if 0 <= nr < rows and 0 <= nc < cols and grid[nr][nc] != '#' and (nr, nc) not in dist:
                    dist[(nr, nc)] = dist[(r, c)] + 1
                    queue.append((nr, nc))
        return dist

    def apply_move(self, positions, dr, dc, grid, rows, cols):
        pos_set = set(positions)
        desired = {}
        for r, c in positions:
            nr, nc = r + dr, c + dc
            if 0 <= nr < rows and 0 <= nc < cols and grid[nr][nc] != '#':
                desired[(r, c)] = (nr, nc)
            else:
                desired[(r, c)] = (r, c)

        changed = True
        while changed:
            changed = False
            stationary = {p for p, target in desired.items() if p == target}
            for p, target in list(desired.items()):
                if p != target and target in stationary:
                    desired[p] = p
                    changed = True

        return tuple(sorted(desired.values()))

    def solve_region_broadcast(self, region_str):
        grid = [list(line) for line in region_str.strip().splitlines()]
        rows, cols = len(grid), len(grid[0])
        robots = []
        shelters = set()

        for r, row in enumerate(grid):
            for c, ch in enumerate(row):
                if ch == '@':
                    robots.append((r, c))
                elif ch == 'S':
                    shelters.add((r, c))

        dist_map = self.precompute_shelter_dists(grid, shelters)
        start_state = tuple(sorted(robots))

        def heuristic(state):
            return max(dist_map.get(pos, float('inf')) for pos in state)

        pq = [(heuristic(start_state), 0, start_state)]
        visited = {start_state: 0}

        while pq:
            f, g, state = heapq.heappop(pq)

            if visited.get(state, float('inf')) < g:
                continue

            if all(pos in shelters for pos in state):
                return g

            for dr, dc in [(-1, 0), (1, 0), (0, -1), (0, 1)]:
                next_state = self.apply_move(state, dr, dc, grid, rows, cols)
                if next_state == state:
                    continue
                ng = g + 1
                if ng < visited.get(next_state, float('inf')):
                    visited[next_state] = ng
                    nf = ng + heuristic(next_state)
                    heapq.heappush(pq, (nf, ng, next_state))

        raise ValueError("No solution found for region")

    def run_solve_region_broadcast(self):
        solution = [self.solve_region_broadcast(region_str) for region_str in self.regions]
        self.broadcast_cost = math.prod(solution)


class SprawlingWarehouse:
    def __init__(self):
        self.plan = []
        self.result = 2026
        self.number_of_locations = 0

    def read_plan(self):
        with open("puzzles/day11") as f:
            self.plan = [
                line.strip() for line in f
            ]

    def solve_all_sections(self):
        self.read_plan()

        LINE_RE = re.compile(r"^acc = (?P<op>acc \+ -?\d+|-?\d+ - acc)(?: if acc (?P<cmp>[<>]) (?P<val>-?\d+))?$")

        for raw in self.plan:
            line = raw.strip()
            if not line:
                continue

            m = LINE_RE.match(line)
            if not m:
                raise ValueError(f"Neznámy riadok: {line}")

            op = m.group("op")
            cmp_op = m.group("cmp")
            val = m.group("val")

            if cmp_op is not None:
                target = int(val)
                if cmp_op == "<" and not (self.result < target):
                    continue
                if cmp_op == ">" and not (self.result > target):
                    continue

            if op.startswith("acc + "):
                self.result += int(op.split("+", 1)[1])
            else:
                x = int(op.split(" - ", 1)[0].strip())
                self.result = x - self.result

    @staticmethod
    def _normalize_intervals(intervals):
        valid = [(lo, hi) for lo, hi in intervals if lo <= hi]
        if not valid:
            return []
        valid.sort(key=lambda iv: (iv[0], iv[1]))
        merged = [valid[0]]
        for lo, hi in valid[1:]:
            p_lo, p_hi = merged[-1]
            if math.isfinite(p_hi) and math.isfinite(lo) and lo <= p_hi + 1:
                merged[-1] = (p_lo, max(p_hi, hi))
            elif lo <= p_hi:
                merged[-1] = (p_lo, max(p_hi, hi))
            else:
                merged.append((lo, hi))
        return merged

    def _intersect_intervals(self, intervals, lo, hi):
        return self._normalize_intervals([
            (max(a_lo, lo), min(a_hi, hi))
            for a_lo, a_hi in intervals
            if max(a_lo, lo) <= min(a_hi, hi)
        ])

    def _invert_op_intervals(self, intervals, op):
        if op.startswith("acc + "):
            x = int(op.split("+", 1)[1])
            return self._normalize_intervals([(lo - x, hi - x) for lo, hi in intervals])
        x = int(op.split(" - ", 1)[0].strip())
        return self._normalize_intervals([(x - hi, x - lo) for lo, hi in intervals])

    def solve_part2_intervals(self, target_value=2026):
        if not self.plan:
            self.read_plan()

        line_re = re.compile(
            r"^acc = (?P<op>acc \+ -?\d+|-?\d+ - acc)(?: if acc (?P<cmp>[<>]) (?P<val>-?\d+))?$"
        )
        intervals = [(float(target_value), float(target_value))]

        for raw in reversed(self.plan):
            line = raw.strip()
            if not line:
                continue

            m = line_re.match(line)
            if not m:
                raise ValueError(f"Neznámy riadok: {line}")

            op = m.group("op")
            cmp_op = m.group("cmp")
            val = m.group("val")

            if cmp_op is None:
                intervals = self._invert_op_intervals(intervals, op)
                continue

            y = int(val)
            if cmp_op == "<":
                taken_cond = (-math.inf, float(y - 1))
                skipped_cond = (float(y), math.inf)
            else:
                taken_cond = (float(y + 1), math.inf)
                skipped_cond = (-math.inf, float(y))

            from_taken = self._intersect_intervals(self._invert_op_intervals(intervals, op), *taken_cond)
            from_skipped = self._intersect_intervals(intervals, *skipped_cond)
            intervals = self._normalize_intervals(from_taken + from_skipped)

        return intervals

    def solve_part2(self, target_value=2026):
        intervals = self.solve_part2_intervals(target_value=target_value)
        for lo, hi in intervals:
            self.number_of_locations += int(hi - lo + 1)
        return self.number_of_locations


class UnfathomableWorkshop:
    DIRS = L, R, U, D = -1, 1, -1000, 1000

    def __init__(self, text=None, path="puzzles/day12"):
        self.text = text
        self.path = path
        self.recs = {}
        self.muns = {}
        self.n = 0
        self.doors = {}
        self.steps = {}
        self.result = 0

    @staticmethod
    def _parse(grid):
        return {
            c + r * UnfathomableWorkshop.D: x
            for r, l in enumerate(grid)
            for c, x in enumerate(l)
            if x != "#"
        }

    def read_plan(self):
        cls = type(self)
        if self.text is None:
            with open(self.path, encoding="utf-8") as f:
                self.text = f.read()

        chunks = self.text.split('Room "')[1:]
        self.recs = {}
        self.muns = {}
        sizes = set()

        for chunk in chunks:
            lines = [line.strip() for line in chunk.splitlines() if line.strip()]
            name = lines[0].rstrip('":')
            grids = lines[1:]
            n = len(grids[0])
            if len(grids) != 2 * n:
                raise ValueError(
                    f"Miestnosť {name!r} má {len(grids)} riadkov máp, očakávané je {2 * n}."
                )
            sizes.add(n)
            self.recs[name[0]] = self._parse(grids[:n])
            self.muns[name[0]] = self._parse(grids[n : 2 * n])

        if len(sizes) != 1:
            raise ValueError(f"Nejednotná veľkosť miestností: {sizes}")
        self.n = sizes.pop()

        mid = self.n // 2
        self.doors = {
            cls.L: mid * cls.D,
            cls.R: mid * cls.D + (self.n - 1),
            cls.U: mid,
            cls.D: (self.n - 1) * cls.D + mid,
        }

        missing = [
            (kind, room_name, d, p)
            for kind, rooms in (("recs", self.recs), ("muns", self.muns))
            for room_name, grid in rooms.items()
            for d, p in self.doors.items()
            if p not in grid and (p + d) not in grid
        ]
        if missing:
            raise ValueError(f"Chýbajúce dvere: {missing[:10]}")

    def _flatten(self, room, direction):
        dist = {}
        todo = [(self.doors[direction], direction, 0)]

        for pos, d, cost in todo:
            if (pos, d) in dist:
                continue
            dist[(pos, d)] = cost
            if pos in room:
                tile = room[pos]
                if tile not in self.steps:
                    raise KeyError(f"Neznámy symbol miestnosti: {tile!r}")
                if d not in self.steps[tile]:
                    raise KeyError(f"Chýbajúci smer {d} pre symbol {tile!r}")
                for e, c in self.steps[tile][d].items():
                    todo.append((pos + e, -e, cost + c))

        return {
            e: dist[(p + e, -e)]
            for e, p in self.doors.items()
            if (p + e, -e) in dist
        }

    def solve_all_sections(self, expansions=9):
        cls = type(self)
        self.read_plan()

        self.steps = {".": {d: {e: 1 for e in cls.DIRS if e != d} for d in cls.DIRS}}

        for rooms in [self.muns] + [self.recs] * expansions:
            self.steps = {
                r: {d: self._flatten(rooms[r], d) for d in cls.DIRS}
                for r in rooms
            }

        self.result = self.steps["T"][cls.L][cls.R] - 1
        return self.result


def __main__():
    dusty_shed = DustyShed()
    dusty_shed.three_most_common()
    print(f"Multiplied three most common items are : {dusty_shed.sol1}")
    dusty_shed.three_least_common()
    print(f"Multiplied three least common items are : {dusty_shed.sol2}")

    fulminating_farmland = FulminatingFarmland()
    fulminating_farmland.measure_unrearanged_travel_distance()
    print(f"Measured travel distance is : {fulminating_farmland.total_distance}")
    fulminating_farmland.measure_rearanged_travel_distance()
    print(f"Measured rearanged travel distance is : {fulminating_farmland.rearanged_distance}")

    foggy_forest = FoggyForest()
    foggy_forest.calculate_squares()
    print(f"Number of squares with fog: {foggy_forest.num_squares}")
    foggy_forest.calculate_rotated_squares()
    print(f"Number of rotated squares with fog: {foggy_forest.rotated_num_squares}")

    perilious_pier = PeriliousPier()
    perilious_pier.calculate_number_of_instructions()
    print(f"Minimum number of instructions: {perilious_pier.number_of_instructions}")
    perilious_pier.single_instruction_count()
    print(f"Single instruction count: {perilious_pier.single_instruction}")

    rhythmic_factory = RhytmicFactory()
    rhythmic_factory.calculate_sum_three_presses()
    print(f"Sum of three presses: {rhythmic_factory.sum_three_presses}")
    rhythmic_factory.calculate_sum_any_number_of_presses()
    print(f"Sum of any number of presses: {rhythmic_factory.sum_of_any_number_of_presses}")

    obscured_airfield = ObscuredAirfield()
    obscured_airfield.find_middle_number()
    print(f"Middle number is : {obscured_airfield.middle_number}")
    obscured_airfield.find_coords_for_2026()
    print(f"Coordinates of light 2026 are : {obscured_airfield.coords_2026}")

    lava_flows = LavaFlows()
    lava_flows.find_shovel_coords()
    print(f"Shovel coordinates are : {lava_flows.shovel_coords}")
    x, y = lava_flows.solve_instructions()
    print(f"Coordinates of light 2026 are : {x},{y}")

    password_decoder = WordPass()
    password_decoder.read_plan()
    password_decoder.decode_password()
    print(f"Decoded password is : {password_decoder.password}")
    password_decoder.decode_long_password()
    print(f"Decoded long password is : {password_decoder.password}")

    mainboard_traces = MainboardTraces()
    mainboard_traces.read_board()
    mainboard_traces.solve_part1()
    print(f"Part 1 solution: {mainboard_traces.part1_time}")
    #mainboard_traces.solve_part2()
    print(f"Part 2 solution: {mainboard_traces.part2_time}")

    icy_expanse = IcyExpanse()
    icy_expanse.read_plan()
    icy_expanse.solve_all_regions()
    print(f"Minimum cost for icy expanse: {icy_expanse.min_cost}")
    icy_expanse.run_solve_region_broadcast()
    print(f"Broadcast cost for icy expanse: {icy_expanse.broadcast_cost}")

    sprawling_warehouse = SprawlingWarehouse()
    sprawling_warehouse.read_plan()
    sprawling_warehouse.solve_all_sections()
    print(f"Minimum cost for sprawling warehouse: {sprawling_warehouse.result}")
    sprawling_warehouse.solve_part2()
    print(f"Part 2 solution for sprawling warehouse: {sprawling_warehouse.number_of_locations}")

    unfathomable_workshop = UnfathomableWorkshop()
    unfathomable_workshop.solve_all_sections()
    print(f"Result for unfathomable workshop: {unfathomable_workshop.result}")


if __name__ == "__main__":
    __main__()
