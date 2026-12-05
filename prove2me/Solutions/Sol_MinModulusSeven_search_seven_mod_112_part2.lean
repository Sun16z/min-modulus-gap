import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P2_c0 : checkUnit 112 47 4 46 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P2_c1 : checkUnit 112 47 5 6 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P2_c2 : checkUnit 112 47 5 16 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P2_c3 : checkUnit 112 47 5 29 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P2_c4 : checkUnit 112 47 5 64 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P2_c5 : checkUnit 112 47 6 7 21 = true := by decide +kernel

theorem solution :
    checkUnit 112 47 4 46 111 = true ∧
    checkUnit 112 47 5 6 15 = true ∧
    checkUnit 112 47 5 16 28 = true ∧
    checkUnit 112 47 5 29 63 = true ∧
    checkUnit 112 47 5 64 111 = true ∧
    checkUnit 112 47 6 7 21 = true :=
  ⟨MinModulusSeven.Cert112.P2_c0, MinModulusSeven.Cert112.P2_c1, MinModulusSeven.Cert112.P2_c2, MinModulusSeven.Cert112.P2_c3, MinModulusSeven.Cert112.P2_c4, MinModulusSeven.Cert112.P2_c5⟩
