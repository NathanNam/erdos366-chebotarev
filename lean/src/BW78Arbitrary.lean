import BW78Context
namespace Erdos366.BillGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
variable {β : Type}
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} [Fintype β]

/-- One finite code radius separates the entire table. -/
theorem fits_all {Y ι : Type} [Fintype Y] [Fintype ι] (v : Y → Vec ι) :
    ∃ n, Fits v n ∧ ∀ y y', Erdos366.Literal.encode ι n (v y) = Erdos366.Literal.encode ι n (v y') → v y = v y' := by
  let a := fun z : Y × ι => (v z.1 z.2).natAbs
  let n := Finset.univ.sup a
  have hn : Fits v n := fun y i => Finset.le_sup (f := a) (Finset.mem_univ (y,i))
  exact ⟨n,hn,Erdos366.Literal.separates hn⟩

/-- Fix the design and the finite table before any choice of context.
The radius for the literal reading can be chosen at this stage. -/
def Billed (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    (I : Sector) (t : Tree β Unit) (tag : β → Sector) (size : ℝ) (ok : Prop) :=
  let U := background (fun n => ↥(L n)) tag
  let x := Erdos366.ImageGate.inputs M L
  let B := table A.pos A.delta (frame E)
  let F : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates B
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
    (v : Y → Vec (Fin (batch G) × Index E)) (r : Design),
    Form I (slack G) (cap t G) F x t p v ∧ Layout I (slack G) (cap t G) F r x t p v ∧
    V.Typed (rootSector t) v ∧
    (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
    Priced (slack G) (cap t G) x t p v ∧
    (∃ n, Fits v n ∧ ∀ y y', Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y) =
      Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y') → v y = v y') ∧
    (∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
      [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
      (Γ : Ctx T P) (f : ∀ i, P i → Code L), Γ.Local (fun _ => U) f → Supplied Γ f x t →
      UniformOver p I F r x t v Γ f D (finrank ℚ E) G ∧
      ∀ [Countable α], (∀ i, u ≠ pure i) → (AtZero Γ f ∨ ok) →
        Charged A M p I r t v Γ f D ∧
        ∀ {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
          {j : ∀ i, Q i → P i}, Γ.Ext Ξ j →
          Charged A M p I r t v Ξ (fun i => f i ∘ j i) D) ∧
    ∀ {α : Type} [Countable α] {u : Ultrafilter α}, (∀ i, u ≠ pure i) →
      ∀ T : Series u,
        let Γ := Ctx.base T (X := fun _ => Code L) (fun _ => U)
        Charged A M p I r t v Γ (fun _ => id) D ∧
        ∀ {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
          {j : ∀ i, Q i → Code L}, Γ.Ext Ξ j → Charged A M p I r t v Ξ j D

theorem bill_for (A : Sites (𝓞 E) Z (batch G))
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {I : Sector} {t : Tree β Unit} {tag : β → Sector} {size : ℝ} {ok : Prop}
    (det : ok → Determines (Erdos366.ImageGate.inputs M L) t)
    (hg : 4 ≤ log G) (hd : depth t ≤ D) (hj : Centered (radius G) (rootSector t))
    (ht : Ordered I t) (tagged : labels tag t)
    (data : Presented A D M L I t tag size ok) :
    Billed A D M L I t tag size ok := by
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,run,fresh⟩ := data
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fits_all v,?_,?_⟩
  · intro α u T P _ _ Γ f lc sup
    obtain ⟨uni,inst⟩ := run Γ f lc sup
    refine ⟨uni,?_⟩
    intro _ free z
    obtain ⟨first,more⟩ := inst free z
    let g := fun l (a : ↥(L l)) (ij : Fin (batch G) × Index E) =>
      (frame E).symm ((M l).mulVec a.val ij.1) ij.2
    obtain ⟨y,hy⟩ := finite_bounds g
    have hx := tagged_inputs tagged g hy
    refine ⟨charge_install free A M hg hd hj ht hx la lc sup (z.imp_right det) first,?_⟩
    intro Q _ _ Ξ j ext
    exact charge_install free A M hg hd hj ht hx la (lc.ext ext) (supplied_ext sup ext)
      ((z.imp_right det).imp_left fun hz => by unfold AtZero at hz; exact hz.ext ext) (more ext)
  · intro α _ u free T Γ
    let g := fun l (a : ↥(L l)) (ij : Fin (batch G) × Index E) =>
      (frame E).symm ((M l).mulVec a.val ij.1) ij.2
    obtain ⟨y,hy⟩ := finite_bounds g
    have hx := tagged_inputs tagged g hy
    obtain ⟨_,lc,hz,sup⟩ := raw_floor T tag g t
    obtain ⟨first,more⟩ := fresh free T
    refine ⟨charge_install free A M hg hd hj ht hx la lc sup (.inl hz) first,?_⟩
    intro Q _ _ Ξ j ext
    unfold AtZero at hz
    exact charge_install free A M hg hd hj ht hx la (lc.ext ext) (supplied_ext sup ext)
      (.inl (hz.ext ext)) (more ext)

/-- Arbitrary bounded alphabets at the same arithmetic sites. The cost
does not require injectivity. For the fresh product and its extensions
the finite-image conclusion needs no injectivity either. -/
theorem arbitrary_bill (E : Type) [Field E] [NumberField E] (D : ℕ) :
    ∃ K, Control E K ∧ ∀ C : ℝ, ∀ᶠ G : ℕ in atTop, Ready D (finrank ℚ E) G C ∧
    ∀ (S : Finset ℕ) (q : ℕ), 0 < q → q ∉ S →
    ∀ {Z : Type} [Fintype Z] (A : Sites (𝓞 E) Z (batch G)),
      (∀ σ : E →+* ℂ,
        ‖σ A.delta‖ ≤ (((∏ p ∈ insert q S, p^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) →
    ∀ {β : Type} [Fintype β] {t : Tree β Unit} {I : Sector} (tag : β → Sector),
    depth t ≤ D → Centered (radius G) (rootSector t) → Ordered I t → labels tag t →
    ∀ (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
      (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
      (a : β → ℝ),
    (∀ n i j (σ : E →+* ℂ), ‖σ (M n i j)‖ ≤ exp (3*(log G)^3)) →
    (∀ n, 0 ≤ a n) → (∀ n (b : ↥(L n)) j (σ : E →+* ℂ), ‖σ (b.val j)‖ ≤ exp (a n)) →
    Billed A D M L I t tag
      (Erdos366.ShadowHeight.total a t + (nodes t + 1 : ℝ) * leafLoss G K +
        (nodes t:ℝ) * gateLoss G (finrank ℚ E) q K S + log K) (Determines (Erdos366.ImageGate.inputs M L) t) := by
  obtain ⟨K,ck,all⟩ := arbitrary_batch E D
  refine ⟨K,ck,fun C => ?_⟩
  filter_upwards [all C] with G h
  refine ⟨h.1,?_⟩
  intro S q hq ho Z _ A bd β _ t I tag hd hj ord tags M L _ _ a hm ha hl
  exact bill_for A M L id h.1.1 hd hj ord tags
    (h.2 S q hq ho A bd tag hd hj ord tags M L a hm ha hl)

end
end Erdos366.BillGate
