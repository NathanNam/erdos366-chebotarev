import SK1492Table
import SK1492Array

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

variable [Fintype X] [Nonempty X] (R : Rows X)
    (a : List (Tap1162 R.env))
    {U I J : Type} [Fintype U] [Fintype I] [Fintype J]
    (q : U → Pack1492 K R.env) (o : I → Past1492 K R.env) (W : J → Win K R.env)
    (B : J → Band) (H V : J → ℝ)
    (he : ∀ j (φ : K →+* ℂ) x, ‖φ (arg1492 (W j) x)‖ ≤ Real.exp (V j))
    (k : ℝ)

local notation "N₀" => Fintype.card (All1492 q I J)
local notation "ε₀" => Fintype.equivFin (All1492 q I J)
local notation "ε₁" => Fintype.equivFin U
local notation "ρ" => assemble1492 q o W B H V he
local notation "T₀" => table1492 R a ρ k

theorem at1492 (x : All1492 q I J) :
    ρ (ε₀ x) = array1492 q o W B H V he x := by
  simp only [assemble1492,Function.comp_apply,Equiv.symm_apply_apply]

def inside1492 (u : U) : Group1474 T₀ where
  n := (q u).n
  pos := (q u).pos
  d := (q u).d
  hd := (q u).hd
  g := (q u).g
  B := (q u).B
  disjoint := (q u).disjoint
  col b i := ε₀ (.inl ⟨u,b,i⟩)
  inject := by
    intro x y h
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj ((ε₀).injective h))).2
  bands := by
    intro x i
    change (ρ (ε₀ (.inl ⟨u,x,i⟩))).B = _
    rw [at1492]
    rfl
  sector := (q u).sector
  mass := (q u).mass
  same := (q u).same
  f := (q u).f
  full := by
    intro x i
    let j : All1492 q I J := .inl ⟨u,x,i⟩
    have h : (T₀).w (ε₀ j) = (q u).w x i := by
      change (ρ (ε₀ j)).w = _
      rw [at1492]
      rfl
    unfold full1162 arg1162
    erw [h]
    exact (q u).full x i
  conjugate := by
    intro x i z
    change arg1492 (ρ (ε₀ (.inl ⟨u,x,i⟩))).w z = _
    rw [at1492]
    exact (q u).conjugate x i z
  Y := (q u).Y
  nonneg := (q u).nonneg
  bound := (q u).bound

def whole1492 : Family1475 T₀ where
  q := Fintype.card U
  group i := inside1492 R a q o W B H V he k ((ε₁).symm i)
  separate := by
    intro i j hn x y u v h
    apply hn
    exact (ε₁).symm.injective (Sigma.mk.inj (Sum.inl.inj ((ε₀).injective h))).1
  r i := (ρ i).mode
  unchanged := by
    intro i x j
    change (ρ (ε₀ (.inl ⟨(ε₁).symm i,x,j⟩))).mode = none
    rw [at1492]
    rfl
  legal := by
    intro i
    change match (ρ i).mode with
      | none => (ρ i).w.cut.J = (ρ i).w.cut.I ∧ ∀ x, IsIntegral ℤ (arg1492 (ρ i).w x)
      | some c => ∀ v x, ‖v.embedding (arg1492 (ρ i).w x)‖ ≤ Real.exp (c v)
    have hv := (ρ i).valid
    unfold Slot1492.mode
    cases h : (ρ i).price with
    | none => rw [h] at hv; exact hv
    | some c =>
      rw [h] at hv
      exact fun v x => hv v.embedding x


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.at1492
#print axioms Erdos366.Skeleton.Neutral.inside1492
#print axioms Erdos366.Skeleton.Neutral.whole1492
