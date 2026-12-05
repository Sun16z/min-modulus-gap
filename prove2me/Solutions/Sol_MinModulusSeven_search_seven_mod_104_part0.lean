import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P0_c0 : checkUnitRange 104 47 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P0_c1 : checkUnit 104 47 3 4 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P0_c2 : checkUnit 104 47 3 13 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P0_c3 : checkUnit 104 47 3 20 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P0_c4 : checkUnit 104 47 3 30 50 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P0_c5 : checkUnit 104 47 3 51 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P0_c6 : checkUnit 104 47 4 5 16 = true := by decide +kernel

theorem solution :
    checkUnitRange 104 47 2 2 = true ∧
    checkUnit 104 47 3 4 12 = true ∧
    checkUnit 104 47 3 13 19 = true ∧
    checkUnit 104 47 3 20 29 = true ∧
    checkUnit 104 47 3 30 50 = true ∧
    checkUnit 104 47 3 51 103 = true ∧
    checkUnit 104 47 4 5 16 = true :=
  ⟨MinModulusSeven.Cert104.P0_c0, MinModulusSeven.Cert104.P0_c1, MinModulusSeven.Cert104.P0_c2, MinModulusSeven.Cert104.P0_c3, MinModulusSeven.Cert104.P0_c4, MinModulusSeven.Cert104.P0_c5, MinModulusSeven.Cert104.P0_c6⟩
