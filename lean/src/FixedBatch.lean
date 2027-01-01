import FieldBound
import AW78Literals

namespace Erdos366.FiniteShadow
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs


open NumberField Module
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowGate
open Erdos366.ShadowHeight Erdos366.ShadowProduct
open Erdos366.Literal

variable {β : Type}

theorem shift (a : β → ℝ) (t : Tree β Unit) (c : ℝ) :
    total (fun n => c + a n) t = total a t + (nodes t + 1 : ℝ)*c := by
  induction t with
  | leaf => simp [Erdos366.ShadowHeight.total,nodes,add_comm]
  | node _ _ _ _ il ir =>
    rw [Erdos366.ShadowHeight.total,Erdos366.ShadowHeight.total,il,ir,nodes]
    push_cast
    ring

def leafLoss (G : ℕ) (K : ℝ) := (log G)^2 + 1 + 3*(log G)^3 + log K
def gateLoss (G e q : ℕ) (K : ℝ) (S : Finset ℕ) :=
  log 2 + 3*((log G)^2 + 1 + log e) +
    (log K + log K + (2 * log q + primesCost S K) + log K) + 2*(log G)^5

/-- The same integral output has the embedding bound, finite-image
comparison and uniform price control for arbitrary finite alphabets.
The leaf positions and endpoint conditions are input geometry. -/
theorem fixed_batch (E : Type) [Field E] [NumberField E] (D : ℕ) :
    ∃ K, Control E K ∧ ∀ A : ℝ, ∀ᶠ G : ℕ in atTop, Ready D (finrank ℚ E) G A ∧
    ∀ (hb : 0 < batch G) (S : Finset ℕ) (q : ℕ), 0 < q → q ∉ S →
    ∀ δ : 𝓞 E, (∀ σ : E →+* ℂ,
      ‖σ δ‖ ≤ (((∏ p ∈ insert q S, p^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) →
    ∀ {β : Type} [Fintype β] {B : β → Type} [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
      {t : Tree β Unit} {I : Sector} (tag : β → Sector),
    depth t ≤ D → Centered (radius G) (rootSector t) → Ordered I t → labels tag t →
    ∀ (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
      (x₀ : ∀ n, B n → Fin (batch G) → 𝓞 E) (a : β → ℝ),
    (∀ n i j (σ : E →+* ℂ), ‖σ (M n i j)‖ ≤ exp (3*(log G)^3)) →
    (∀ n, 0 ≤ a n) → (∀ n b j (σ : E →+* ℂ), ‖σ (x₀ n b j)‖ ≤ exp (a n)) →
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
          exp (total a t + (nodes t + 1 : ℝ) * leafLoss G K +
            (nodes t:ℝ) * gateLoss G e q K S + log K)) ∧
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
          ∃ z, Realizes W I m y t z ∧ W.At (up (s*marker G)) (image W w (reduced basis φ) v - z) := by
  obtain ⟨K,c⟩ := control E
  refine ⟨K,c,fun A => ?_⟩
  filter_upwards [uniform_shadow D (finrank ℚ E) finrank_pos A] with G h
  refine ⟨h.1,?_⟩
  intro hb S q hq ho δ bd β _ B _ _ t I tag ht hj ord tags M x₀ a hm ha he ι X R U e basis x H F
  let g := fun n (b : B n) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((M n).mulVec (x₀ n b) ij.1) ij.2
  let a₀ := fun n => leafLoss G K + a n
  have hx : Inputs U x a₀ t := by
    refine tagged_inputs tags g (y := a₀) (fun n => ⟨?_,fun b => ?_⟩)
    · have hp := log_nonneg c.pos.le
      have hg := log_natCast_nonneg G
      have han := ha n
      unfold a₀ leafLoss
      positivity
    · have ea : a₀ n = (log G)^2 + 1 + (3*(log G)^3 + a n) + log K := by
        unfold a₀ leafLoss; ring
      rw [ea]
      exact Erdos366.ShadowField.input c (M n) (hm n) (x₀ n b) (he n b)
  have hk : Fintype.card (Fin (batch G) × Index E) = batch G * finrank ℚ E := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact congrArg (batch G * ·)
      ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,all⟩ := h.2 basis hk ht hj ord hx
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,?_,pr,all,?_⟩
  · intro y i σ
    have eq : total a₀ t = total a t + (nodes t + 1 : ℝ)*leafLoss G K :=
      shift a t (leafLoss G K)
    rw [← eq]
    exact Erdos366.ShadowField.output c hb S hq ho bd (a := a₀) (t := t) (v := v y) (bo y) i σ
  · intro α u T Γ
    obtain ⟨_,loc,hz,sup⟩ := raw_floor T tag g t
    obtain ⟨uni,_,cover⟩ := all Γ (fun _ => id) loc sup
    obtain ⟨k,_,go⟩ := uni
    refine ⟨k,fun s hs => ?_⟩
    obtain ⟨Δ,est,bill⟩ := go (fun _ => s) (Eventually.of_forall fun _ => hs)
    refine ⟨Δ,est,(bill A h.1).1,?_⟩
    intro L _ _ φ W w m y large
    obtain ⟨cov,comp⟩ := cover hs est (Or.inl hz) φ
    obtain ⟨z,hz'⟩ := cov.2.1 large
    exact ⟨z,hz',comp z hz'⟩

end
end Erdos366.FiniteShadow
