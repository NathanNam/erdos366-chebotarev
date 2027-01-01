import BV78Context
namespace Erdos366.ImageGate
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

variable {β : Type}
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} [Fintype β]

/-- The same design covers the fresh product, each supplied context,
and the pulled-back leaves in every extension of that context. -/
def Presented (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    (I : Sector) (t : Tree β Unit) (tag : β → Sector) (size : ℝ) (ok : Prop) :=
  let U := background (fun n => ↥(L n)) tag
  let x := inputs M L
  let B := table A.pos A.delta (frame E)
  let F : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates B
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
    (v : Y → Vec (Fin (batch G) × Index E)) (r : Design),
    Form I (slack G) (cap t G) F x t p v ∧ Layout I (slack G) (cap t G) F r x t p v ∧
    V.Typed (rootSector t) v ∧
    (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
    Priced (slack G) (cap t G) x t p v ∧
    (∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
      [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
      (Γ : Ctx T P) (f : ∀ i, P i → Code L), Γ.Local (fun _ => U) f → Supplied Γ f x t →
      UniformOver p I F r x t v Γ f D (finrank ℚ E) G ∧
      ∀ [Countable α], (∀ i, u ≠ pure i) → (AtZero Γ f ∨ ok) →
        Installed A M p I r t v Γ f D ∧
        ∀ {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
          {j : ∀ i, Q i → P i}, Γ.Ext Ξ j →
          Installed A M p I r t v Ξ (fun i => f i ∘ j i) D) ∧
    ∀ {α : Type} [Countable α] {u : Ultrafilter α}, (∀ i, u ≠ pure i) →
      ∀ T : Series u,
        let Γ := Ctx.base T (X := fun _ => Code L) (fun _ => U)
        Installed A M p I r t v Γ (fun _ => id) D ∧
        ∀ {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
          {j : ∀ i, Q i → Code L}, Γ.Ext Ξ j → Installed A M p I r t v Ξ j D

theorem present (A : Sites (𝓞 E) Z (batch G))
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {I : Sector} {t : Tree β Unit} {tag : β → Sector} {size : ℝ} {ok : Prop}
    (det : ok → Determines (inputs M L) t)
    (data :
      let U := background (fun n => ↥(L n)) tag
      let x := inputs M L
      let B := table A.pos A.delta (frame E)
      let F : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates B
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
        (v : Y → Vec (Fin (batch G) × Index E)) (r : Design),
        Form I (slack G) (cap t G) F x t p v ∧ Layout I (slack G) (cap t G) F r x t p v ∧
        V.Typed (rootSector t) v ∧
        (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
        Priced (slack G) (cap t G) x t p v ∧
        (∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
          [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
          (Γ : Ctx T P) (f : ∀ i, P i → Code L), Γ.Local (fun _ => U) f → Supplied Γ f x t →
          UniformOver p I F r x t v Γ f D (finrank ℚ E) G ∧
          ∀ {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
            {s : ℝ}, 0 ≤ s → Estimate p Γ k x t v (fun _ => s) (cap t G) (slack G) f Δ →
            (AtZero Γ f ∨ Determines x t) →
          ∀ {R : α → Type} [∀ i, Finite (R i)] [∀ i, Ring (R i)] (φ : ∀ i, globalRing A →+* R i),
            let W := canonical Δ
            let w := sample Δ (fun i => (k i).top)
            let m : Unit → ∀ i, R i →+ R i →+ R i := fun _ _ => AddMonoidHom.mul
            let y := fun n => image W (backVal W p w) (reduced B φ) (x n)
            Covers W I m y (s*cap t G) t (image W w (reduced B φ) v) ∧
            ∀ z, Realizes W I m y t z → W.At (up (s*marker G)) (image W w (reduced B φ) v - z))) :
    Presented A D M L I t tag size ok := by
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,all⟩ := data
  let U := background (fun n => ↥(L n)) tag
  have one {α : Type} [Countable α] {u : Ultrafilter α} (free : ∀ i, u ≠ pure i)
      {T : Series u} {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
      {Γ : Ctx T P} {f : ∀ i, P i → Code L} (lc : Γ.Local (fun _ => U) f)
      (sup : Supplied Γ f (inputs M L) t) (h : AtZero Γ f ∨ ok) :
      Installed A M p I r t v Γ f D := by
    obtain ⟨uni,cov⟩ := all Γ f lc sup
    refine install free A M ⟨uni,?_⟩
    intro k Δ s hs est R _ _ φ
    exact cov hs est (h.imp_right det) φ
  have ext {α : Type} [Countable α] {u : Ultrafilter α} (free : ∀ i, u ≠ pure i)
      {T : Series u} {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
      {Γ : Ctx T P} {f : ∀ i, P i → Code L} (lc : Γ.Local (fun _ => U) f)
      (sup : Supplied Γ f (inputs M L) t) (h : AtZero Γ f ∨ ok)
      {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
      {j : ∀ i, Q i → P i} (e : Γ.Ext Ξ j) :
      Installed A M p I r t v Ξ (fun i => f i ∘ j i) D := by
    apply one free (lc.ext e) (supplied_ext sup e)
    exact h.imp_left fun hz => by unfold AtZero at hz; exact hz.ext e
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,?_,?_⟩
  · intro α u T P _ _ Γ f lc sup
    refine ⟨(all Γ f lc sup).1,?_⟩
    intro _ free h
    refine ⟨one free lc sup h,?_⟩
    intro Q _ _ Ξ j e
    exact ext free lc sup h e
  · intro α _ u free T Γ
    obtain ⟨_,lc,hz,sup⟩ := raw_floor T tag
      (fun l (a : ↥(L l)) (ij : Fin (batch G) × Index E) =>
        (frame E).symm ((M l).mulVec a.val ij.1) ij.2) t
    refine ⟨one free lc sup (.inl hz),?_⟩
    intro Q _ _ Ξ j e
    exact ext free lc sup (.inl hz) e

/-- Arbitrary bounded alphabets at the same arithmetic sites. The cost
does not require injectivity. For the fresh product and its extensions
the finite-image conclusion needs no injectivity either. -/
theorem arbitrary_batch (E : Type) [Field E] [NumberField E] (D : ℕ) :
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
    Presented A D M L I t tag
      (Erdos366.ShadowHeight.total a t + (nodes t + 1 : ℝ) * leafLoss G K +
        (nodes t:ℝ) * gateLoss G (finrank ℚ E) q K S + log K) (Determines (inputs M L) t) := by
  obtain ⟨K,ck,all⟩ := fixed_batch E D
  refine ⟨K,ck,fun C => ?_⟩
  filter_upwards [all C] with G h
  refine ⟨h.1,?_⟩
  intro S q hq ho Z _ A bd β _ t I tag hd hj ord tags M L _ _ a hm ha hl
  apply present A M L id
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,run,_⟩ :=
    h.2 A.pos S q hq ho A.delta bd (B := fun l => ↥(L l)) tag hd hj ord tags
      M (fun _ b => b.val) a hm ha hl
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,?_⟩
  intro α u T P _ _ Γ f lc sup
  obtain ⟨uni,_,cov⟩ := run Γ f lc sup
  exact ⟨uni,cov⟩

end
end Erdos366.ImageGate
