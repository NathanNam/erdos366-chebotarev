import SK1557Single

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


open Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 7200000
set_option maxRecDepth 23000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap)
    (z : Fin q.p.A × Fin (Count d)) (F : ℝ)

abbrev slots1557 (G : ℕ) := Fin (G-1) ⊕ Unit

def row1557 : (Fin q.p.A × Fin (Count d)) ≃ (slots1557 G → Fin (Count d)) where
  toFun y := Sum.elim (fun k => (rank1543 d p₀ t q y).1 k) (fun _ => y.2)
  invFun w := (q.word.symm (fun k => reserveOrder187 d (w (.inl k))),w (.inr ()))
  left_inv := by
    rintro ⟨a,b⟩
    simp [rank1543]
  right_inv := by
    intro w
    funext z
    rcases z with k|⟨⟩
    · simp [rank1543]
    · rfl

def col1557 : (Fin q.p.A × Alphabet d) ≃ (slots1557 G → Alphabet d) where
  toFun x := Sum.elim (q.word x.1) (fun _ => x.2)
  invFun w := (q.word.symm (fun k => w (.inl k)),w (.inr ()))
  left_inv := by
    rintro ⟨a,b⟩
    simp
  right_inv := by
    intro w
    funext z
    rcases z with k|⟨⟩
    · simp
    · rfl

def matrix1557 : slots1557 G → Rows d :=
  Sum.elim (fun k => past1497 (reserveRows187 d) Move1493Wide.M t k.val) (fun _ => i.M)

def massTable1557 : slots1557 G → Alphabet d → ℝ :=
  Sum.elim (fun k => factors (if k.val < t.length then scaledMass d else 0) (reserveDepth d p₀ G))
    (fun _ => factors (scaledMass d) (reserveDepth d p₀ G))

def activeMass1557 : Alphabet d → ℝ := Sum.elim (scaledMass d) (fun _ => 0)

def scale1557 (x : Fin q.p.A × Alphabet d) :=
  Real.exp F * ∏ k, massTable1557 d p₀ t k (col1557 d p₀ t q x k)

def depth1557 (σ : E →+* ℂ) :=
  F + ∑ k, localDepth1557 (matrix1557 d t i k) (massTable1557 d p₀ t k)
    (row1557 d p₀ t q z k) σ

omit [IsGalois ℚ E] in
theorem rankOrder1557 (y : Fin q.p.A × Fin (Count d))
    (h : row1557 d p₀ t q y < row1557 d p₀ t q z) :
    rank1543 d p₀ t q y < rank1543 d p₀ t q z := by
  refine ⟨⟨fun k => h.1 (.inl k),h.1 (.inr ())⟩,?_⟩
  intro hh
  apply h.2
  rintro (k|⟨⟩)
  · exact hh.1 k
  · exact hh.2

omit [IsGalois ℚ E] in
theorem depthSum1557 :
    (∑ σ : E →+* ℂ, depth1557 d p₀ t q i z F σ) =
      (Module.finrank ℚ E:ℝ)*F + ∑ k, gamma (matrix1557 d t i k)
        (massTable1557 d p₀ t k) (· < ·) (row1557 d p₀ t q z k) := by
  have card : Fintype.card (E →+* ℂ) = Module.finrank ℚ E :=
    (Fintype.card_congr (RingHom.equivRatAlgHom E ℂ)).trans (AlgHom.card ℚ E ℂ)
  unfold depth1557
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,
    Finset.sum_comm]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => totalLocal1557 _ _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slots1557
#print axioms Erdos366.Skeleton.Neutral.row1557
#print axioms Erdos366.Skeleton.Neutral.col1557
#print axioms Erdos366.Skeleton.Neutral.matrix1557
#print axioms Erdos366.Skeleton.Neutral.massTable1557
#print axioms Erdos366.Skeleton.Neutral.activeMass1557
#print axioms Erdos366.Skeleton.Neutral.scale1557
#print axioms Erdos366.Skeleton.Neutral.depth1557
#print axioms Erdos366.Skeleton.Neutral.rankOrder1557
#print axioms Erdos366.Skeleton.Neutral.depthSum1557
