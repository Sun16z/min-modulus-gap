import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P1_c0 : checkUnit 112 47 3 41 58 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P1_c1 : checkUnit 112 47 3 59 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P1_c2 : checkUnit 112 47 4 5 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P1_c3 : checkUnit 112 47 4 13 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P1_c4 : checkUnit 112 47 4 20 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P1_c5 : checkUnit 112 47 4 29 45 = true := by decide +kernel

theorem solution :
    checkUnit 112 47 3 41 58 = true ∧
    checkUnit 112 47 3 59 111 = true ∧
    checkUnit 112 47 4 5 12 = true ∧
    checkUnit 112 47 4 13 19 = true ∧
    checkUnit 112 47 4 20 28 = true ∧
    checkUnit 112 47 4 29 45 = true :=
  ⟨MinModulusSeven.Cert112.P1_c0, MinModulusSeven.Cert112.P1_c1, MinModulusSeven.Cert112.P1_c2, MinModulusSeven.Cert112.P1_c3, MinModulusSeven.Cert112.P1_c4, MinModulusSeven.Cert112.P1_c5⟩
