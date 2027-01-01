import SK1529Scope
import SK229End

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
open Global366.GainLink.Packet
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  {cap W₀ : ℝ} (t : List (Move1493Wide d G cap)) (a : Array1497Wide d p₀ t W₀)
  (i : Move1493Wide d G cap)

def rank1543 (z : Fin a.p.A × Fin (Count d)) :
    (Fin (G-1) → Fin (Count d)) × Fin (Count d) :=
  ((reserveOrder187 d).symm ∘ a.word z.1,z.2)

omit [IsGalois ℚ E] in
theorem order1543 :
    let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
    let I := cells229 (XZ d a.p) (Fin (Count d))
    ∃ o : I ≃ Fin (Fintype.card I),
      (∀ x y, rank1543 d p₀ t a x.1 < rank1543 d p₀ t a y.1 → o x < o y) ∧
      Antitone (fun k => u (o.symm k).1) := by
  intro u I
  have hk : Function.Injective (rank1543 d p₀ t a) := by
    intro x y h
    have hs := congrArg Prod.snd h
    have hf := congrArg Prod.fst h
    refine Prod.ext (a.word.injective ?_) hs
    funext j
    exact (reserveOrder187 d).symm.injective (congrFun hf j)
  refine batchOrder229 _ hk (batch G) u ?_
  intro x y h
  unfold u
  rw [a.top,a.top]
  refine add_le_add (add_le_add le_rfl ?_) (i.order h.2)
  apply Finset.sum_le_sum
  intro k _
  unfold levels1497Wide
  rcases pastCases1497 (0 : Alphabet d → ℝ)
    (fun z : Move1493Wide d G cap => z.h ∘ (reserveOrder187 d).symm) t k.val with e|⟨z,e⟩
  · rw [e]
    exact le_rfl
  · rw [e]
    exact z.order (h.1 k)

omit [IsGalois ℚ E] in
theorem sweep1543 (l : ℕ) (R e : ℝ) :
    let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
    let b := (𝔼 z, u z) - radius203 G cap
    let lo : Fin a.p.A × Fin (Count d) → ℝ := fun _ => b
    let q := asFactors1497Wide d p₀ pr t a
    let v := fun z : Fin a.p.A × Fin (Count d) => q.width l z.1 + selectedWidth187 d p₀ G i.M z.2
    let I := cells229 (XZ d a.p) (Fin (Count d))
    let f := value228 (XZ d a.p) sys pr l i.M (debit228 d a.p id sys pr l)
    let F := linear203 (tariff1493 d a.p p₀ i.M (q.width l)) 0
    (∀ o : I ≃ Fin (Fintype.card I),
      (∀ x y, rank1543 d p₀ t a x.1 < rank1543 d p₀ t a y.1 → o x < o y) →
      Antitone (fun k => u (o.symm k).1) →
      ∃ w : FinPlace E, step229 (XZ d a.p) i.M pr l w o lo (u ⊔ lo) v R e) →
    f (u ⊔ lo) - f lo ≤ F (u ⊔ lo) - F lo +
        ((Count d:ℝ)*R) * (𝔼 z, ((u ⊔ lo) z - lo z)) + (Count d:ℝ)*e := by
  intro u b lo q v I f F step
  let : Nonempty (Fin (Count d)) := ⟨firstIdx187 d⟩
  obtain ⟨o,ho,ha⟩ := order1543 d p₀ t a i
  obtain ⟨w,hw⟩ := step o ho ha
  have h := raise229 (XZ d a.p) i.M pr l sys w (pure229 d a.p id pr l)
    o lo (u ⊔ lo) v R e (debit228 d a.p id sys pr l) le_sup_right
    (fun _ _ h => sup_le_sup (ha h) le_rfl) hw
  simp only [Fintype.card_fin] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rank1543
#print axioms Erdos366.Skeleton.Neutral.order1543
#print axioms Erdos366.Skeleton.Neutral.sweep1543
