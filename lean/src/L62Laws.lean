import L62Flags
import L62Unique

/-! The length itself realizes the content laws. Thus uniqueness applies
to the entire finitely presented domain without any chosen filtration. -/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {p : Nat.Primes} (F : Fontaine p)

theorem length_laws {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0) :
    ContentLaws F t (length F) := by
  constructor
  · intro M _ _ _ _
    exact (refined_sized F (.zero M)).eq_length F
  · intro M N P _ _ _ _ _ _ f g hf he hg hM _ hP
    exact exact_add F f g hf he hg (piece_refined F ht hn hM.2.1 hM.2.2 hM.1)
      (piece_refined F ht hn hP.2.1 hP.2.2 hP.1)
  · intro b hb hb0 _
    exact length_pair F hb hb0

theorem content_unique_fp {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0)
    (v : ∀ (M : Type) [AddCommGroup M] [Module F.A M], ℝ) (hv : ContentLaws F t v)
    {M : Type} [AddCommGroup M] [Module F.A M] (h : ContentDomain F t M) :
    v M = length F M :=
  content_unique F ht hn v hv (piece_refined F ht hn h.2.1 h.2.2 h.1) h.2.1 h.2.2

end
end Global366.Jet.L62

#print axioms Global366.Jet.L62.length_laws
#print axioms Global366.Jet.L62.content_unique_fp
