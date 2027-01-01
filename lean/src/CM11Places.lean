import CL11Final
namespace Erdos366.SplitDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.BatchGate Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]

/-- The prime g⁻¹v, written as the pullback, with the direction
fixed by reduction of g(x) at v. -/
def primeAt (v : PPlace E p) (g : Gal(E/ℚ)) : Ideal (𝓞 E) :=
  (v.val.comap g.toRingHom).asIdeal

/-- At a split prime the fibre of the embedding-to-place map is a
singleton. Composing a fixed embedding with g therefore distinguishes g. -/
theorem distinct (sp : Split E p) (v : PPlace E p) :
    Function.Injective (primeAt v) := by
  intro g k e
  have eq : v.comap g.toRingHom = v.comap k.toRingHom :=
    Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext e)
  let w := v.comap g.toRingHom
  have deg : w.val.deg = 1 := by
    rw [FinPlace.deg,(sp w.val w.property).1,(sp w.val w.property).2,one_mul]
  have unique := (Nat.card_eq_one_iff_unique.mp
    ((w.card_fiber (PadicAlgCl p)).trans deg)).1
  have hg : PPlace.ofHom p (v.embedding.comp g.toRingHom) = w := by
    rw [← PPlace.comap_ofHom,PPlace.ofHom_embedding]
  have hk : PPlace.ofHom p (v.embedding.comp k.toRingHom) = w := by
    rw [← PPlace.comap_ofHom,PPlace.ofHom_embedding,← eq]
  have h := congrArg Subtype.val (unique.allEq
    ⟨v.embedding.comp g.toRingHom,hg⟩ ⟨v.embedding.comp k.toRingHom,hk⟩)
  ext x
  exact v.embedding.injective (RingHom.congr_fun h x)

end
end Erdos366.SplitDigits
