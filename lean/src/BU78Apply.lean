import BU78Bound
namespace Erdos366.SameGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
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

open Erdos366.ShadowHeight

variable (E : Type) [Field E] [NumberField E]

/-- One output for the actual codebooks. The same design and integral
values work in the price and finite-ring tests. -/
def Built [Fintype β] (D G : ℕ) (hb : 0 < batch G) (S : Finset ℕ)
    (δ : 𝓞 E) (t : Tree β Unit)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ n, Fintype ↥(L n)] [∀ n, Nonempty ↥(L n)]
    (width K A : ℝ) : Prop :=
    let B := fun n => ↥(L n)
    let x₀ := fun n (b : B n) => b.val
    let tag := sectorOf t
    let I := Erdos366.ShadowAngles.ambient
    let ι := Fin (batch G) × Index E
    let X := ∀ n, B n
    let R := Erdos366.RingGate.Extension (batch G) δ
    let U := background B tag
    let e := finrank ℚ E
    let basis := table hb δ (frame E)
    let x := ports (fun n b (ij : Fin (batch G) × Index E) =>
       (frame E).symm ((M n).mulVec (x₀ n b) ij.1) ij.2)
    let H := cap t G
    let F : Unit → Law ι := fun _ => coordinates basis
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
      (v : Y → Vec ι) (r : Design),
      Form I (slack G) H F x t p v ∧ Layout I (slack G) H F r x t p v ∧
      V.Typed (rootSector t) v ∧ (∀ y i (σ : E →+* ℂ),
        ‖σ (frame E (fun j => v y (i,j)))‖ ≤
          exp (width + lossFactor (nodes t) e K S * (log G)^5)) ∧
      Priced (slack G) H x t p v ∧
      (∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
        [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
        (Γ : Ctx T P) (f : ∀ i, P i → X), Γ.Local (fun _ => U) f → Supplied Γ f x t →
        UniformOver p I F r x t v Γ f D e G ∧
        (∀ {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] {Ξ : Ctx T Q}
          {j : ∀ i, Q i → P i}, Γ.Ext Ξ j → UniformOver p I F r x t v Ξ (fun i => f i ∘ j i) D e G) ∧
        ∀ {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
          {s : ℝ}, 0 ≤ s → Estimate p Γ k x t v (fun _ => s) H (slack G) f Δ →
          (AtZero Γ f ∨ Determines x t) →
        ∀ {L : α → Type} [∀ i, Finite (L i)] [∀ i, Ring (L i)] (φ : ∀ i, R →+* L i),
          let W := canonical Δ
          let w := sample Δ (fun i => (k i).top)
          let m : Unit → ∀ i, L i →+ L i →+ L i := fun _ _ => AddMonoidHom.mul
          let y := fun n => image W (backVal W p w) (reduced basis φ) (x n)
          Covers W I m y (s*H) t (image W w (reduced basis φ) v) ∧
          ∀ z, Realizes W I m y t z → W.At (up (s*marker G)) (image W w (reduced basis φ) v - z)) ∧
      ∀ {α : Type} {u : Ultrafilter α} (T : Series u),
        let Γ := Ctx.base T (X := fun _ => X) (fun _ => U)
        ∃ k : ∀ i, Copy (Γ.A i) Y, ∀ s : ℝ, 0 ≤ s →
        ∃ Δ : Ctx T (fun i => (k i).V),
          Estimate p Γ k x t v (fun _ => s) H (slack G) (fun _ => id) Δ ∧
          Within p Γ k Δ (fun _ => s) t G A ∧
        ∀ {L : α → Type} [∀ i, Finite (L i)] [∀ i, Ring (L i)] (φ : ∀ i, R →+* L i),
          let W := canonical Δ
          let w := sample Δ (fun i => (k i).top)
          let m : Unit → ∀ i, L i →+ L i →+ L i := fun _ _ => AddMonoidHom.mul
          let y := fun n => image W (backVal W p w) (reduced basis φ) (x n)
          (∃ d : α → ℝ, Tendsto d (u : Filter α) atTop) →
          ∃ z, Realizes W I m y t z ∧ W.At (up (s*marker G)) (image W w (reduced basis φ) v - z)

/-- The coefficient is fixed before the error parameter and scale.
The width charge is counted once, regardless of the tree shape. -/
theorem apply_all (D : ℕ) :
    ∃ K, Control E K ∧ ∀ A : ℝ, ∀ᶠ G : ℕ in atTop, Ready D (finrank ℚ E) G A ∧
    ∀ (hb : 0 < batch G) (S : Finset ℕ) (q : ℕ), 0 < q → q ∉ S →
    ∀ δ : 𝓞 E, (∀ σ : E →+* ℂ,
      ‖σ δ‖ ≤ (((∏ p ∈ insert q S, p^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) →
    ∀ {β : Type} [Fintype β] {t : Tree β Unit},
    Separate t → depth t ≤ D → Centered (radius G) (rootSector t) →
    Ordered Erdos366.ShadowAngles.ambient t →
    ∀ (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
      (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ n, Fintype ↥(L n)] [∀ n, Nonempty ↥(L n)]
      (width : ℝ), 1 ≤ log G → log q ≤ 2*(log G)^3 →
    (∀ n i j (σ : E →+* ℂ), ‖σ (M n i j)‖ ≤ exp (3*(log G)^3)) →
    (∀ n, LogPrices E (share t n * width) (log G) (L n)) →
    Built E D G hb S δ t M L width K A := by
  obtain ⟨K,ck,h⟩ := fixed_batch E D
  refine ⟨K,ck,fun A => ?_⟩
  filter_upwards [h A] with G go
  refine ⟨go.1,?_⟩
  intro hb S q hp ho δ bd β _ t ht hd hj ord M L _ _ width hg hq hm hpr
  let a := fun n => share t n * width + 3*(log G)^3
  have b := go.2 hb S q hp ho δ bd (B := fun n => ↥(L n)) (sectorOf t)
    hd hj ord (tags ht _ (fun _ _ => rfl)) M (fun n l => l.val) a hm
    (fun n => (letter_bound E (hpr n)).1) (fun n => (letter_bound E (hpr n)).2)
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,all,fresh⟩ := b
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,?_,pr,all,fresh⟩
  intro y i σ
  apply (bo y i σ).trans
  apply exp_le_exp.mpr
  rw [sum_width ht a width (3*(log G)^3) (fun _ _ => rfl)]
  linarith only [polylog (e := finrank ℚ E) (nodes t) S ck.pos hg hq]

end
end Erdos366.SameGate
