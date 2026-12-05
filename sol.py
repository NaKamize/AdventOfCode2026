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


def __main__():
    dusty_shed = DustyShed()
    dusty_shed.three_most_common()
    print(f"Multiplied three most common items are : {dusty_shed.sol1}")
    dusty_shed.three_least_common()
    print(f"Multiplied three least common items are : {dusty_shed.sol2}")



if __name__ == "__main__":
    __main__()
