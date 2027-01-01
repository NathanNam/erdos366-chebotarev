import BF79Padded
import OAI.NumberTheory.Beal.Segre
import OAI.NumberTheory.Transcendence.Arith.Place.Below

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {g : Angle} {J : Sector} {h d : ℝ}
open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
variable {K : Type} [Field K] [NumberField K]

/- Adapted from the private encode and mask_test proofs in openai/math,
OAI/NumberTheory/Beal/Segre.lean, under the bundled Apache 2.0 license.
We use a module over the prime field so we can encode one entire padded vector. -/
theorem linear_test (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (V : Type) [AddCommGroup V] [Finite V] [Module (ZMod p) V]
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (c : Cut)
    (f : X → V) (hf : A.Typed c.I f) (t : ℝ) :
    ∃ τ : Test K A, τ.Taps ∧ ∀ (v : FinPlace K) (κ : ℝ) (Z : ScaledModel v κ),
      τ.read Z = (Probe.mask (I := c.I) c.J 0 (up t)).read (fun _ => f) := by
  have : Nontrivial (ModO K p) := by
    rw [← Finite.one_lt_card_iff_nontrivial, ModO.card]
    exact one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt Module.finrank_pos.ne'
  let q : ZMod p →+* ModO K p := ZMod.castHom (ringChar.dvd (ModO.cast_self _)) _
  let b := Module.finBasis (ZMod p) V
  let e := AddMonoidHom.pi fun i => q.toAddMonoidHom.comp (b.coord i).toAddMonoidHom
  have he : Function.Injective e := fun _ _ u =>
    b.equivFun.injective (funext fun j => q.injective (congrFun u j))
  choose lift hl using (modO_surjective (K := K) (n := p))
  let a (i : Fin (Module.finrank (ZMod p) V)) (y : V) := lift (e y i)
  let τ (i) : Tap K A := ⟨c, a i ∘ f, hf.post _, p⟩
  refine ⟨∑ i, Test.tap (τ i) t,(Test.all_sum ..).mpr fun _ _ => Test.all_tap _ _ _,?_⟩
  intro v κ Z
  rw [Test.read_sum]
  have r (i) : (Test.tap (τ i) t).read Z =
      (Probe.mask (I := c.I) c.J 0 (up t)).read (fun _ x => e (f x) i) := by
    rw [Test.read_tap, Tap.read]
    dsimp only [τ]
    rw [Read.tapMod_ne_zero]
    simp only [Function.comp_apply,a,hl]
  simp_rw [r]
  refine Read.ext fun W x hx => ?_
  have ht (i) : ∀ᶠ _ : Z.ι in Z.U, A.Typed c.I (fun y => e (f y) i) :=
    .of_forall fun _ => hf.post (fun z => e z i)
  rw [World.sees_finset_sup, World.sees_read (.of_forall fun _ => hf)]
  simp only [World.sees_read (ht _), hx, true_and, Finset.mem_univ, forall_true_left]
  refine (World.has_mask_pi c.le (fun j ω => e (f (x j ω)))).symm.trans ?_
  exact ⟨World.has_mask_of_injective c.le (fun _ => e) (.of_forall fun _ => he),
    fun k => k.mask_map c.le _⟩

end
end Erdos366.FreshGate
