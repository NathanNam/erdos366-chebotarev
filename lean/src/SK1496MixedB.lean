import SK1496MixedA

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
open scoped BigOperators

variable (r : TestIndex d ⊕ Current d ≃ Fin (Count d))
  (M : Matrix (TestIndex d) (Current d) (𝓞 E))

omit [IsGalois ℚ E] in
theorem bijMix1496 (hm : Function.Bijective M.mulVec) :
    Function.Bijective (allMix1496 d r M).mulVec := by
  have hf : Function.Bijective (blockMix1496 d M).mulVec := by
    constructor
    · intro u v h
      rw [actMix1496,actMix1496] at h
      have hz (c : Current d) : u (.inr (.inr c)) = v (.inr (.inr c)) := congrFun h (.inr c)
      have ht := hm.1 (show M.mulVec (fun c =>
          u (joinMix1496 d (.inl c)) + u (.inr (.inr c))) =
          M.mulVec (fun c => v (joinMix1496 d (.inl c)) + v (.inr (.inr c))) from
        funext fun i => congrFun h (.inl i))
      funext z
      obtain ⟨i|j,rfl⟩ := (joinMix1496 d).surjective z
      · have hp := congrFun ht i
        change u (joinMix1496 d (.inl i)) + u (.inr (.inr i)) =
          v (joinMix1496 d (.inl i)) + v (.inr (.inr i)) at hp
        rw [hz] at hp
        exact add_right_cancel hp
      · exact hz j
    · intro w
      obtain ⟨u,hu⟩ := hm.2 (fun i => w (.inl i))
      refine ⟨Sum.elim (fun c => u c - w (.inr c)) (fun c => w (.inr c)) ∘
        (joinMix1496 d).symm, ?_⟩
      rw [actMix1496]
      have he (i : Current d) : (joinMix1496 d).symm (.inr (.inr i)) = .inr i := rfl
      simp only [Function.comp_apply,Equiv.symm_apply_apply,he,Sum.elim_inl,Sum.elim_inr,
        sub_add_cancel,hu]
      funext i
      cases i <;> rfl
  have eq (u : Alphabet d → 𝓞 E) :
      (allMix1496 d r M).mulVec u = (blockMix1496 d M).mulVec u ∘ r.symm := rfl
  constructor
  · intro u v h
    apply hf.1
    rw [eq,eq] at h
    funext a
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun h (r a)
  intro w
  obtain ⟨u,h⟩ := hf.2 (w ∘ r)
  exact ⟨u, by rw [eq,h]; funext i; simp⟩

omit [IsGalois ℚ E] in
theorem entriesMix1496 {H : ℝ} (h : 1 ≤ H) (hb : boundedEntries M H) :
    boundedEntries (allMix1496 d r M) H := by
  intro i c σ
  obtain ⟨a | b,rfl⟩ := r.surjective i
  · rw [leftMix1496]
    rcases c with k | (j|z)
    · exact hb a (.inl k) σ
    · exact hb a (.inr j) σ
    · exact hb a z σ
  rw [rightMix1496]
  dsimp only
  split
  · simpa using h
  · simpa using zero_le_one.trans h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bijMix1496
#print axioms Erdos366.Skeleton.Neutral.entriesMix1496
