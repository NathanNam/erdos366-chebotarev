import SK242Lift
import SK242Marks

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


open Global366.GainLink.Packet
variable {C D : Type} [Fintype C] [Fintype D]

omit [IsGalois ℚ E] in
/-- One and the same full-alphabet witness recovers the restricted
signed discrepancy. Both the cap and the entry bound are parameters. -/
theorem full242 (e : C ⊕ D ≃ Alphabet d) (p : Plan d G)
    (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    {B H : ℝ} (hB : 1 ≤ B) (hH : 0 ≤ H)
    (M : Matrix (Fin (Fintype.card C)) C (𝓞 E))
    (hm : Function.Bijective M.mulVec) (hb : boundedEntries M B)
    (h : Fin (Fintype.card C) → ℝ) (ha : Antitone h) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H) :
    let u := restrictTo d p (fun c => e (.inl c))
    let s := factors (scaledMass d) (reserveDepth d p₀ G)
    ∃ (N : Rows d) (k : Fin (Count d) → ℝ),
      Function.Bijective N.mulVec ∧ boundedEntries N B ∧ Antitone k ∧
      (∀ i, 0 ≤ k i ∧ k i ≤ H) ∧
      discrepancy d (XZ d p) sys p₀ pr N k =
        prefixMean G fun l => increment u sys pr l M h -
          ∑ i, h i * (fee u pr l + gamma M (fun c => s (e (.inl c))) (· < ·) i -
            discount212 d.mesh (Fintype.card L) (fun c => marks242 d (e (.inl c))) M i) := by
  intro u s
  obtain ⟨N,k,hn,he,hk,hk',hs⟩ := transfer242 d e M p id sys pr d.mesh (Fintype.card L)
    (marks242 d) s hB hH hm hb h ha hh
  refine ⟨N,k,hn,he,hk,hk',?_⟩
  unfold discrepancy
  refine congrArg (prefixMean G) (funext fun l => ?_)
  unfold prediction
  simp only [deduction242]
  exact hs l

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.full242
