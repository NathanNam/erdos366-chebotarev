import CF76Direct
namespace Erdos366.DualGate
open Erdos366.OmitGate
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

/-- Both installations precede all choices of additive forms, literal or
finite targets, depths and lists. The original ring comparison is retained. -/
theorem dual_uniform {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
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
          Comparisons Γ I z t D e G s Δ j y σ Ξ k w ∧
          Direct t D e G s Δ j y σ Ξ k w := by
  intro z U S
  obtain ⟨hs',Q,fq,nq,Δ,j,y,full,rest⟩ :=
    omit_uniform hd ht basis f la hx lc zero lg he hb depthBound center hk hs
  refine ⟨hs',Q,fq,nq,Δ,j,y,full,?_⟩
  intro ρ _ _ σ
  obtain ⟨W,fw,nw,Ξ,k,w,sub,cmp⟩ := rest σ
  exact ⟨W,fw,nw,Ξ,k,w,sub,cmp,direct_of_finite basis cmp⟩

end
end Erdos366.DualGate
