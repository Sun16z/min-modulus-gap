import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P1_c0 : checkUnit 104 47 4 17 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P1_c1 : checkUnit 104 47 4 31 72 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P1_c2 : checkUnit 104 47 4 73 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P1_c3 : checkUnit 104 47 5 6 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P1_c4 : checkUnit 104 47 5 23 86 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P1_c5 : checkUnit 104 47 5 87 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P1_c6 : checkUnit 104 47 6 7 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P1_c7 : checkUnit 104 47 6 33 103 = true := by decide +kernel

theorem solution :
    checkUnit 104 47 4 17 30 = true ∧
    checkUnit 104 47 4 31 72 = true ∧
    checkUnit 104 47 4 73 103 = true ∧
    checkUnit 104 47 5 6 22 = true ∧
    checkUnit 104 47 5 23 86 = true ∧
    checkUnit 104 47 5 87 103 = true ∧
    checkUnit 104 47 6 7 32 = true ∧
    checkUnit 104 47 6 33 103 = true :=
  ⟨MinModulusSeven.Cert104.P1_c0, MinModulusSeven.Cert104.P1_c1, MinModulusSeven.Cert104.P1_c2, MinModulusSeven.Cert104.P1_c3, MinModulusSeven.Cert104.P1_c4, MinModulusSeven.Cert104.P1_c5, MinModulusSeven.Cert104.P1_c6, MinModulusSeven.Cert104.P1_c7⟩
