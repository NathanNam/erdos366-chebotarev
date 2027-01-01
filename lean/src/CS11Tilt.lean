import CQ11Final
namespace Erdos366.TwoCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.MixedGate Erdos366.TapPrice
open Filter
open scoped Classical
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {V : Type} [Fintype V] [Nonempty V] {K : Sector} {P : Plane} {D : ℝ}

/-- A held floor and a typed finite alphabet suffice on any separated body. -/
theorem gain {X : Type} [Finite X] [Nonempty X] {L : PriceModel}
    {A : Env X} {b : Body L X} {f : X → V}
    (hb : b.Sep) (ht : A.Typed K f) (h0 : Holds b (tap L 0 f))
    (hw : (K.w {0,P} - K.dot 0) * Real.log (Fintype.card V) ≤ D) :
    0 ≤ (b + tap L P f).cost A - b.cost A ∧
      (b + tap L P f).cost A - b.cost A ≤ D := by
  let := Fintype.ofFinite X
  refine ⟨sub_nonneg.mpr (cost_mono A hb (hb.add_right _) (b.le_add _)),?_⟩
  exact (sub_le_iff_le_add'.mpr (Erdos366.Splice.charge hb ht h0 P)).trans hw

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {X : α → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {Γ : Ctx T X} {f : ∀ i, X i → V}

/-- The full assignment is retained, so a later test may depend on the
discarded variable. An arbitrary auxiliary environment and body are allowed. -/
theorem tilt_margin (ht : ∀ᶠ i in u, (Γ.A i).Typed K (f i))
    (h0 : ∀ᶠ i in u, Holds (Γ.b i) (tap (T.lab i) 0 (f i)))
    (hw : (K.w {0,P} - K.dot 0) * Real.log (Fintype.card V) ≤ D) :
    Margin Γ (Γ.more (fun i => tap (T.lab i) P (f i))) (fun _ => id)
      (Asymptotic.const u D) := by
  have ha : 0 ≤ D := by
    obtain ⟨i,hs,ht',hz⟩ := (Γ.sep.and (ht.and h0)).exists
    have e := gain hs ht' hz hw
    exact e.1.trans e.2
  refine ⟨by simpa using (Asymptotic.const_strictMono (u := u)).monotone ha,?_⟩
  intro R _ _ C c hc _
  let Y := Γ.more (fun i => tap (T.lab i) P (f i))
  have m : moved (T := T) (fun i : α => @id (X i)) c = c := by
    funext i
    exact Body.comap_id _
  rw [m]
  have hfull : ∀ᶠ i in u,
      |(((Y.b i).comap Prod.fst + c i).cost ((Y.A i).prod (C i)) -
        (Y.b i).cost (Y.A i)) -
        (((Γ.b i).comap Prod.fst + c i).cost ((Γ.A i).prod (C i)) -
          (Γ.b i).cost (Γ.A i))| ≤ D := by
    filter_upwards [ht,h0,Γ.sep,hc] with i ti zi si ci
    have t : ((Γ.A i).prod (C i)).Typed K (f i ∘ Prod.fst) :=
      ti.comp Env.local_fst
    have z := (zi.comap (Prod.fst : X i × R i → X i)).right (c i)
    rw [Body.comap_tap] at z
    have a := gain si ti zi hw
    have b := gain ci t z hw
    simp only [Y, Ctx.more_b, Ctx.more_A]
    rw [Body.comap_add,Body.comap_tap,add_right_comm _ _ (c i)]
    apply abs_le.mpr
    constructor <;> linarith only [a.1,a.2,b.1,b.2]
  unfold amount Ctx.price
  rw [← Asymptotic.mk_sub,← Asymptotic.mk_sub,← Asymptotic.mk_sub,
    ← Asymptotic.mk_const, abs_le]
  constructor
  · rw [← map_neg]
    apply Asymptotic.mk_mono
    exact hfull.mono fun _ h => (abs_le.mp h).1
  · apply Asymptotic.mk_mono
    exact hfull.mono fun _ h => (abs_le.mp h).2

theorem add_tilt {Z : α → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {B : Ctx T Z} {j : ∀ i, X i → Z i} {a : Asymptotic u}
    (path : Chain B Γ j a)
    (ht : ∀ᶠ i in u, (Γ.A i).Typed K (f i))
    (h0 : ∀ᶠ i in u, Holds (Γ.b i) (tap (T.lab i) 0 (f i)))
    (hw : (K.w {0,P} - K.dot 0) * Real.log (Fintype.card V) ≤ D) :
    Chain B (Γ.more (fun i => tap (T.lab i) P (f i))) j
      (a + Asymptotic.const u D) :=
  Chain.step path (Γ.more_ext _) (tilt_margin ht h0 hw)

end
end Erdos366.TwoCuts
