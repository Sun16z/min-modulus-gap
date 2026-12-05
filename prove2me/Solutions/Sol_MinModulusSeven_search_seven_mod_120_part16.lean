import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c0 : checkRoot 120 3 27 65 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c1 : checkRoot 120 3 66 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c2 : checkRoot 120 4 5 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c3 : checkRoot 120 5 6 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c4 : checkRoot 120 6 7 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c5 : checkRoot 120 8 9 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c6 : checkRoot 120 10 11 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c7 : checkRoot 120 12 13 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c8 : checkRoot 120 15 16 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c9 : checkRoot 120 20 21 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c10 : checkRoot 120 24 25 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c11 : checkRoot 120 30 31 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c12 : checkRoot 120 40 41 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P16_c13 : checkRoot 120 60 61 119 = true := by decide +kernel

theorem solution :
    checkRoot 120 3 27 65 = true ∧
    checkRoot 120 3 66 119 = true ∧
    checkRoot 120 4 5 119 = true ∧
    checkRoot 120 5 6 119 = true ∧
    checkRoot 120 6 7 119 = true ∧
    checkRoot 120 8 9 119 = true ∧
    checkRoot 120 10 11 119 = true ∧
    checkRoot 120 12 13 119 = true ∧
    checkRoot 120 15 16 119 = true ∧
    checkRoot 120 20 21 119 = true ∧
    checkRoot 120 24 25 119 = true ∧
    checkRoot 120 30 31 119 = true ∧
    checkRoot 120 40 41 119 = true ∧
    checkRoot 120 60 61 119 = true :=
  ⟨MinModulusSeven.Cert120.P16_c0, MinModulusSeven.Cert120.P16_c1, MinModulusSeven.Cert120.P16_c2, MinModulusSeven.Cert120.P16_c3, MinModulusSeven.Cert120.P16_c4, MinModulusSeven.Cert120.P16_c5, MinModulusSeven.Cert120.P16_c6, MinModulusSeven.Cert120.P16_c7, MinModulusSeven.Cert120.P16_c8, MinModulusSeven.Cert120.P16_c9, MinModulusSeven.Cert120.P16_c10, MinModulusSeven.Cert120.P16_c11, MinModulusSeven.Cert120.P16_c12, MinModulusSeven.Cert120.P16_c13⟩
