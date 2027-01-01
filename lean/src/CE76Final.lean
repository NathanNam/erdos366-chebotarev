import CE76Cross
import CE76Prepare
namespace Erdos366.OmitGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
variable {κ β α : Type} [Fintype κ] {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {t : Tree β Unit} {I : Sector}
    {R X Y ι : κ → Type} [∀ a, Ring (R a)]
    [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)] [∀ a, Fintype (Y a)] [∀ a, Nonempty (Y a)]
    [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    {A : ∀ a, Env (X a)} {B : ∀ a, Env (Y a)} {p : ∀ a, Path (A a) (B a)}
    {x : ∀ a, β → X a → Vec (ι a)} {v : ∀ a, Y a → Vec (ι a)}
    {r : κ → Design} {a₀ : κ → β → ℝ} [Nonempty κ] {D e G : ℕ} {s : ℝ}

/-- Choose the full tuple first, then a separate installation for each
finite nonempty selection, then all quotients, further reductions,
heights and lists. A selection can omit or repeat coordinates. -/
theorem omit_uniform {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (basis : ∀ a, Vec (ι a) ≃+ R a) (f : ∀ a i, P i → X a)
    (la : ∀ a, Layout I (slack G) (cap t G)
      (fun _ => Erdos366.QuotientTerm.coordinates (basis a)) (r a) (x a) t (p a) (v a))
    (hx : ∀ a, Inputs (A a) (x a) (a₀ a) t)
    (lc : ∀ a, Γ.Local (fun _ => A a) (f a)) (zero : ∀ a, AtZero Γ (f a))
    (lg : 4 ≤ Real.log G) (he : 0 < e) (hb : 0 < batch G) (depthBound : depth t ≤ D)
    (center : Centered (radius G) (rootSector t))
    (hk : ∀ a, Fintype.card (ι a) = batch G * e) (hs : 0 ≤ s) :
    let z := fun a n i w => basis a (x a n (f a i w))
    let U := fun a => Set.range (basis a ∘ v a)
    let S := s * (batch G : ℝ) * (rootSector t).mass
    (0 ≤ S ∧ (0 < s → 0 < S)) ∧
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : ∀ a i, Q i → R a),
      Installed Γ I z t D e G s U Δ j y ∧
      ∀ {ρ : Type} [Fintype ρ] [Nonempty ρ] (σ : ρ → κ),
        ∃ (W : α → Type) (_ : ∀ i, Finite (W i)) (_ : ∀ i, Nonempty (W i))
          (Ξ : Ctx T W) (k : ∀ i, W i → P i) (w : ∀ b i, W i → R (σ b)),
          Installed (R := fun b => R (σ b)) Γ I (fun b => z (σ b)) t D e G s
            (fun b => U (σ b)) Ξ k w ∧
          Comparisons Γ I z t D e G s Δ j y σ Ξ k w := by
  intro z U S
  have hm : 0 < (rootSector t).mass := by
    by_contra! hle
    have h₀ := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4 by norm_num) hle)
      (Real.exp_pos (2*(Real.log (G:ℝ))^4)).le
    exact (not_lt_of_ge h₀) (lt_of_lt_of_le zero_lt_one (root_lower center))
  have sn : 0 ≤ S := by unfold S; positivity
  obtain ⟨Q,fq,nq,Δ,j,y,hfull⟩ :=
    prepare_family hd ht basis f la hx lc zero lg he hb depthBound center hk hs
  refine ⟨⟨sn,fun pos => by unfold S; positivity⟩,Q,fq,nq,Δ,j,y,hfull,?_⟩
  intro ρ _ _ σ
  obtain ⟨W,fw,nw,Ξ,k,w,hsub⟩ :=
    prepare_family (κ := ρ) (R := fun b => R (σ b)) (X := fun b => X (σ b))
      (Y := fun b => Y (σ b)) (ι := fun b => ι (σ b)) (A := fun b => A (σ b))
      (B := fun b => B (σ b)) (p := fun b => p (σ b)) (x := fun b => x (σ b))
      (v := fun b => v (σ b)) (r := fun b => r (σ b)) (a₀ := fun b => a₀ (σ b))
      hd ht (fun b => basis (σ b)) (fun b => f (σ b)) (fun b => la (σ b))
      (fun b => hx (σ b)) (fun b => lc (σ b)) (fun b => zero (σ b))
      lg he hb depthBound center (fun b => hk (σ b)) hs
  exact ⟨W,fw,nw,Ξ,k,w,hsub,compare_families ht sn hfull σ hsub⟩

end
end Erdos366.OmitGate
