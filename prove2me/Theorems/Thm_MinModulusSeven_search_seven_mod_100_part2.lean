import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

theorem MinModulusSeven.search_seven_mod_100_part2 :
    checkUnitRange 100 39 9 9 = true ∧
    checkUnitRange 100 39 10 13 = true ∧
    checkUnitRange 100 39 14 18 = true ∧
    checkUnitRange 100 39 19 98 = true ∧
    checkRoot 100 2 3 15 = true ∧
    checkRoot 100 2 16 33 = true ∧
    checkRoot 100 2 34 99 = true ∧
    checkRoot 100 4 5 99 = true ∧
    checkRoot 100 5 6 99 = true ∧
    checkRoot 100 10 11 99 = true ∧
    checkRoot 100 20 21 99 = true ∧
    checkRoot 100 25 26 99 = true ∧
    checkRoot 100 50 51 99 = true := by sorry
