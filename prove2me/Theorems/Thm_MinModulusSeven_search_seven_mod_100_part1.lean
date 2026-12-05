import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

theorem MinModulusSeven.search_seven_mod_100_part1 :
    checkUnit 100 39 4 44 99 = true ∧
    checkUnit 100 39 5 6 22 = true ∧
    checkUnit 100 39 5 23 64 = true ∧
    checkUnit 100 39 5 65 99 = true ∧
    checkUnit 100 39 6 7 36 = true ∧
    checkUnit 100 39 6 37 99 = true ∧
    checkUnitRange 100 39 7 7 = true ∧
    checkUnitRange 100 39 8 8 = true := by sorry
