import SK1492Family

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

local notation "F₀" => whole1492 R a q o W B H V he k

theorem stored1492 (x : Active1492 q) :
    ε₀ (.inl x) ∈ used1475 F₀ := by
  rcases x with ⟨u,i,j⟩
  obtain ⟨s,rfl⟩ := (ε₁).symm.surjective u
  exact ⟨⟨s,i⟩,j,rfl⟩

theorem external1492 (x : I ⊕ J) :
    ε₀ (.inr x) ∉ used1475 F₀ := by
  rintro ⟨⟨s,i⟩,j,h⟩
  change ε₀ (.inl ⟨(ε₁).symm s,i,j⟩) = _ at h
  have hx := (ε₀).injective h
  cases hx

variable [IsGalois ℚ K]
theorem sumGroups1492 (κ : ℝ) :
    aggregate1478 F₀ κ explicit1486 = ∑ u, (q u).fee κ := by
  exact (ε₁).symm.sum_comp (fun u => (q u).fee κ)

omit [IsGalois ℚ K] in
theorem sumExtra1492 (κ : ℝ) (v : InfinitePlace K) :
    extra1476 F₀ κ v = (∑ i, κ * ordinary1492 (o i).w (o i).B v.embedding) +
      ∑ j, κ * (W j).cut.I.mass * Real.log 5 / (B j).lo := by
  let f := fun i : Fin N₀ => if i ∈ used1475 F₀ then (0 : ℝ) else κ *
    (match (ρ i).mode with
     | none => ordinary1492 (ρ i).w (ρ i).B v.embedding
     | some _ => (ρ i).w.cut.I.mass * Real.log 5 / (ρ i).B.lo)
  change (∑ i, f i) = _
  rw [← (ε₀).sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hn : (∑ x : Active1492 q, f (ε₀ (.inl x))) = 0 := by
    apply sum_eq_zero
    intro x _
    exact ite_eq_left (stored1492 R a q o W B H V he k x)
  rw [hn,zero_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun j _ => ?_)
  · dsimp only [f]
    erw [ite_eq_right (external1492 R a q o W B H V he k (.inl i)),at1492]
    rfl
  · dsimp only [f]
    erw [ite_eq_right (external1492 R a q o W B H V he k (.inr j)),at1492]
    change κ * ((W j).cut.I.mass * Real.log 5 / (B j).lo) = _
    ring


omit [IsGalois ℚ K] in
theorem sumBills1492 (κ : ℝ) :
    (∑ v : InfinitePlace K, (Place.inf v).weight * extra1476 F₀ κ v) =
      (∑ i, (o i).fee κ) + ∑ j, κ * (W j).cut.I.mass * Real.log 5 / (B j).lo := by
  simp only [sumExtra1492,mul_add,sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [mul_sum]
    rw [sum_comm]
    rfl
  · exact (places1471 (K:=K) (fun _ => ∑ j, κ * (W j).cut.I.mass *
      Real.log 5 / (B j).lo)).symm.trans (by simp)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stored1492
#print axioms Erdos366.Skeleton.Neutral.external1492
#print axioms Erdos366.Skeleton.Neutral.sumGroups1492
#print axioms Erdos366.Skeleton.Neutral.sumExtra1492
#print axioms Erdos366.Skeleton.Neutral.sumBills1492
