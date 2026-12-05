from collections import Counter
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


if __name__ == "__main__":
    __main__()
