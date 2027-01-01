import SK1186End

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


open Erdos366.Sim
open Matrix Finset Real Erdos366.Chain Erdos366.Noise Erdos366.Head WindowPrice
open scoped BigOperators
attribute [local instance] Test1162.fx Test1162.nx
set_option maxHeartbeats 9100000
set_option maxRecDepth 97000
variable {K : Type} [Field K] [NumberField K] {t : ℕ} {T : Fin t → Test1162 K}
  (C : Cascade1162 T) {φ : InfinitePlace K → (K →+* ℂ)}

theorem oriented1187 (h : ∀ v, InfinitePlace.mk (φ v) = v) (τ : K →+* ℂ) (C₀ : ℝ) :
    let v := InfinitePlace.mk τ
    ∃ W : Plan692 (Edge1074 (Fin C.m) C.n) (Fin C.m) C.n,
      W.p = masses1186 C C.n ∧ W.l = freq1186 C 0 ∧
      (∀ j : Fin W.bs.length, (W.bs.get j).l = freq1186 C (j.val+1)) ∧
      (∀ i, (Real.exp (W.ρ (W.e i)) : ℂ) =
        (Real.exp C₀ : ℂ) * inlet (tail W.p) W.bs i i) ∧
      target1138 W.bs W.p (samples1186 C τ) W.μ (nodeKey W.bs W.e)
        (nodeKey_injective W.bs W.e W.labels) / 2 -
        (∑ i, ∑ j : Fin (W.bs.length+1), masses1186 C j.val i * track691 W.bs W.e W.ρ i j) +
        (∑ i, masses1186 C 0 i * (C₀ + (log (masses1186 C 0 i) -
          eulerMascheroniConstant)/2)) = nodeTotal1162 T C v (φ v) := by
  intro v
  rcases InfinitePlace.mk_eq_iff.mp (h v) with e | e
  · obtain ⟨W,_,_,hp,_,hl,ho,hr,hnet⟩ := attach1186 C v (φ v) C₀
    rw [e] at hnet
    refine ⟨W,hp,hl,ho,hr,?_⟩
    rw [e]
    exact hnet
  obtain ⟨W,_,_,hp,_,hl,ho,hr,hnet⟩ :=
    attach1186 (conjugate1185 T C) v (ComplexEmbedding.conjugate (φ v)) C₀
  rw [same1185,e] at hnet
  exact ⟨W,hp,hl,ho,hr,hnet⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oriented1187
