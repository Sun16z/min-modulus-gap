import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P2_c0 : checkUnit 110 39 5 15 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P2_c1 : checkUnit 110 39 5 25 44 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P2_c2 : checkUnit 110 39 5 45 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P2_c3 : checkUnit 110 39 6 7 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P2_c4 : checkUnit 110 39 6 22 52 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P2_c5 : checkUnit 110 39 6 53 109 = true := by decide +kernel

theorem solution :
    checkUnit 110 39 5 15 24 = true ∧
    checkUnit 110 39 5 25 44 = true ∧
    checkUnit 110 39 5 45 109 = true ∧
    checkUnit 110 39 6 7 21 = true ∧
    checkUnit 110 39 6 22 52 = true ∧
    checkUnit 110 39 6 53 109 = true :=
  ⟨MinModulusSeven.Cert110.P2_c0, MinModulusSeven.Cert110.P2_c1, MinModulusSeven.Cert110.P2_c2, MinModulusSeven.Cert110.P2_c3, MinModulusSeven.Cert110.P2_c4, MinModulusSeven.Cert110.P2_c5⟩
