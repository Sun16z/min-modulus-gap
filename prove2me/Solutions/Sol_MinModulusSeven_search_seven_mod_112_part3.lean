import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P3_c0 : checkUnit 112 47 6 22 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P3_c1 : checkUnit 112 47 6 42 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P3_c2 : checkUnit 112 47 7 8 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P3_c3 : checkUnit 112 47 7 22 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P3_c4 : checkUnit 112 47 7 50 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P3_c5 : checkUnit 112 47 8 9 27 = true := by decide +kernel

theorem solution :
    checkUnit 112 47 6 22 41 = true ∧
    checkUnit 112 47 6 42 111 = true ∧
    checkUnit 112 47 7 8 21 = true ∧
    checkUnit 112 47 7 22 49 = true ∧
    checkUnit 112 47 7 50 111 = true ∧
    checkUnit 112 47 8 9 27 = true :=
  ⟨MinModulusSeven.Cert112.P3_c0, MinModulusSeven.Cert112.P3_c1, MinModulusSeven.Cert112.P3_c2, MinModulusSeven.Cert112.P3_c3, MinModulusSeven.Cert112.P3_c4, MinModulusSeven.Cert112.P3_c5⟩
