import SK924End
import SK920End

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


open Matrix Finset Real Erdos366.Chain Erdos366.Noise Sensor WindowPrice PowerPrice
variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] {N : ℕ}
    (p l : ℕ → D → ℝ) (α : ℝ) (x : Fin N → X → D → ℂ)
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
local notation "I₀" => D ⊕ (Fin N × D)

def backward925 (k : ℕ) : X → D → ℂ := if h : k < N then x (Fin.rev ⟨k,h⟩) else 0

theorem build925 (h₀ : ∀ i, 0 < p 0 i) (hn : ∀ i, 0 < p N i)
    (hi : Function.Injective (l 0)) (C : Fin N → ℝ)
    (hc : ∀ j : Fin N, feasible918 (fun i => (Sum.inr (j,i) : I₀))
      (l j.val) (l (j.val+1)) (p j.val) (p (j.val+1)) (x j) (C j)) :
    ∃ W : Plan692 I₀ D N, W.e = Sum.inl ∧ W.l = l 0 ∧ W.p = p N ∧ W.μ = 0 ∧
      (∀ j : Fin W.bs.length, (W.bs.get j).l = l (j.val+1)) ∧
      (∀ i, (exp (W.ρ (W.e i)) : ℂ) =
        (exp (middle923 p α i) : ℂ) * inlet (tail W.p) W.bs i i) ∧
      net923 p α (backward925 x) W.labels W.ρ ≤
        (∑ i, p N i) * (1-eulerMascheroniConstant)/2 + (∑ i, p 0 i)*exp (-2*α)/2 +
          ∑ j, C j := by
  choose b he ho hL hU hl hc' using hc
  have hb := labels741 b (fun j i => congrFun (he j) i)
  let bs := List.ofFn b
  have hn' : bs.length = N := List.length_ofFn
  have hg (j : Fin bs.length) : bs.get j = b (Fin.cast hn' j) := by
    rw [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  have hl' (j : Fin bs.length) : (bs.get j).l = l (j.val+1) := by rw [hg,ho];rfl
  obtain ⟨W,hbs,he',hl₀,hp,hm,hw,hw'⟩ :=
    chain924 p l α (backward925 x) hb hn' h₀ hn hi
      (fun j => by rw [hg]; exact hl (Fin.cast hn' j))
      (fun j i => congrFun (hl' j) i)
      (fun j => by rw [hg];exact hL (Fin.cast hn' j))
      (fun j => by rw [hg];exact hU (Fin.cast hn' j))
  refine ⟨W,he',hl₀,hp,hm,by rw [hbs]; exact hl',hw,?_⟩
  rw [hw',← (finCongr hn').sum_comp C]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  have hx : backward925 x j.rev.val = x (Fin.cast hn' j) := by
    unfold backward925
    rw [dite_eq_left (lt_of_lt_of_eq j.rev.isLt hn')]
    refine congrArg x (Fin.ext ?_)
    simp only [Fin.val_rev,Fin.val_cast]
    have hh : (List.ofFn b).length = N := List.length_ofFn
    have hj : j.val < (List.ofFn b).length := j.isLt
    omega
  rw [hg,hx]
  exact hc' (Fin.cast hn' j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.backward925
#print axioms Erdos366.Skeleton.Neutral.build925
