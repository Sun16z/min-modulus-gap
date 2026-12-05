import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

theorem MinModulusSeven.search_seven_mod_96_part1 :
    checkUnit 96 31 5 6 24 = true ∧
    checkUnit 96 31 5 25 95 = true ∧
    checkUnit 96 31 6 7 32 = true ∧
    checkUnit 96 31 6 33 95 = true ∧
    checkUnit 96 31 7 8 73 = true ∧
    checkUnit 96 31 7 74 95 = true ∧
    checkUnitRange 96 31 8 8 = true ∧
    checkUnitRange 96 31 9 9 = true := by sorry
