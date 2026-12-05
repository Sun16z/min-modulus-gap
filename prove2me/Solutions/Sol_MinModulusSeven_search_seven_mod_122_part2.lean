import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P2_c0 : checkUnit 122 59 3 65 91 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P2_c1 : checkUnit 122 59 3 92 121 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P2_c2 : checkUnit 122 59 4 5 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P2_c3 : checkUnit 122 59 4 12 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P2_c4 : checkUnit 122 59 4 16 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P2_c5 : checkUnit 122 59 4 20 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P2_c6 : checkUnit 122 59 4 26 32 = true := by decide +kernel

theorem solution :
    checkUnit 122 59 3 65 91 = true ∧
    checkUnit 122 59 3 92 121 = true ∧
    checkUnit 122 59 4 5 11 = true ∧
    checkUnit 122 59 4 12 15 = true ∧
    checkUnit 122 59 4 16 19 = true ∧
    checkUnit 122 59 4 20 25 = true ∧
    checkUnit 122 59 4 26 32 = true :=
  ⟨MinModulusSeven.Cert122.P2_c0, MinModulusSeven.Cert122.P2_c1, MinModulusSeven.Cert122.P2_c2, MinModulusSeven.Cert122.P2_c3, MinModulusSeven.Cert122.P2_c4, MinModulusSeven.Cert122.P2_c5, MinModulusSeven.Cert122.P2_c6⟩
