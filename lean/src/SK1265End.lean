import SK1264End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open Gauss PowerPrice
variable (U : ∀ i, Win K (signal1256 Q i))
    {X Y : Type} [Fintype X] (x : Ordinary1178 Q → X → K)
    (κ₀ C₀ δ S : ℝ) (σ : K →+* ℂ)
    {J : Type} {I D : J → Type} {N : J → ℕ} {r : ℕ}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (W : ∀ i, Plan692 (I i) (D i) (N i))

theorem layout1265 {b : ℝ} (hb : 0 < b) (ε H : ℝ)
    (y : Layout1106 D N (Var Y (coords1262 Q)) r → ℝ)
    (f : Mark1106 D r → ℝ)
    (hy : ∀ j, y (aux1106 N j) = weights1172 (initial1263 Q δ S)
      (fun i => mode1178 Q i = true) (mass1178 Q) (C₀+1/2) b ε Y j) :
    let m := fun i => mode1178 Q i = true
    let ρ := radii1177 x (temp1178 Q) (mode1178 Q) (denominators1263 Q U) (bound1178 Q) σ
    let e := addFee1158 (D:=D) (N:=N) (n:=r)
      (auxPay1173 (ι:=coords1262 Q) m (mass1178 Q) (C₀+1/2) b Y)
    let s := change1076 W (mixedRadius1176 (X:=Y) m ρ (mass1178 Q) (C₀+1/2) b)
      (P:=Mark1106 D r)
    let fee := fee1076 (D:=D) (N:=N) (J:=Var Y (coords1262 Q)) f
    let slot := fun i z => aux1106 (D:=D) (n:=r) (J:=Var Y (coords1262 Q)) N
      (.inl ⟨i,z⟩)
    (∀ i z, y (slot i z) = scores1263 Q U x κ₀ C₀ δ S none i z / b) ∧
    (∀ i z, state1075 y (s + b • e) κ₀ b H (some (slot i z)) =
      scores1263 Q U x κ₀ C₀ δ S (some σ) i z / b) ∧
    (∀ i z, (y + (-ε) • (fee + e)) (slot i z) =
      scores1263 Q U x κ₀ C₀ δ S none i z / b) := by
  intro m ρ e s fee slot
  have hs := states1176 W (initial1263 Q δ S) ρ (mass1178 Q) (C₀+1/2) b κ₀ ε H m hb y f hy
  exact ⟨fun i z => hy (.inl ⟨i,z⟩),
    fun i z => hs.1 (.inl ⟨i,z⟩),fun i z => hs.2 (.inl ⟨i,z⟩)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.layout1265
