import SK202Recede
import SK202Small
import SK202Scaled
import SK202Log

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


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  {m : ℕ} (R : Sheets201 E S n m) {δ : ℝ} (hδ : 0 < δ)
  (k : Option S × Gal(E/ℚ) → Fin m → ℕ)

variable (sys : WindowPrice.System E)

/-- Neither the number of resonant primes nor a maximum chosen
frequency occurs on the right. C and K are fixed before selecting m. -/
theorem extras202 {K C η ε : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hb : inputs d b)
    (hR : ∀ h σ i, shortSheet201 d b h σ η (Real.exp δ) (k (h,σ) i) (R h σ i))
    (hc : ∀ z i, ∑ p ∈ (finiteResonant183 d.mesh ((Real.exp δ)^(k z i)) (Real.exp δ)).toFinset,
      Real.log p.val / p.val ≤ C)
    (hsmall : ∀ z i, ∀ p : Nat.Primes, (∃ q, ShortRows.resonant d.mesh
      ((Real.exp δ)^(k z i)) (Real.exp δ) p q) → damp202 K p ∈ Set.Icc (0:ℝ) 1)
    (hone : ∀ v ∈ extra201 d b a k (Real.exp δ), ∀ j : index201 d a (m := m),
      (∃ q, ShortRows.resonant d.mesh
        ((Real.exp δ) ^ k (j.2.2.2.2.1,j.2.2.1) j.2.2.2.1) (Real.exp δ) v.resPrime q) →
      oneRead202 d b t U a l R hδ k v (damp202 K v.resPrime) j) :
    let T := plain184 d b U a l + wins201 d t a R hδ k
    m * (sys.C.cost (plain d b t U a l) - sys.C.cost T) ≤ ε →
    ∑ v ∈ extra201 d b a k (Real.exp δ),
      v.place.weight * ((sys.W v a.κ₀).cost T - sys.C.cost T) ≤
        (Fintype.card (Option S × Gal(E/ℚ)) : ℝ) * (K*C) * ε := by
  intro T ht
  refine sumLoss202 d b a k hK hC hc (fun v => (sys.W v a.κ₀).cost T - sys.C.cost T)
    he ht (fun v hv => ?_)
  obtain ⟨z,i,q,hq⟩ := extraBand202 d b a k _ v hv
  exact reduced202 d b t U a l sys v (hsmall z i _ ⟨q,hq⟩) _
    (scaled202 d b t U a l R hδ k hb η hR v hv _ (hone v hv))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extras202
