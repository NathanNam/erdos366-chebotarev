import CD76Finish
import CD76Budget
namespace Erdos366.MixedGate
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

/-- Source normalization. One tuple works for all admissible exponents,
all sitewise finite ring images, and all bounded joint schedules. -/
theorem mixed_uniform {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (basis : ∀ a, Vec (ι a) ≃+ R a) (f : ∀ a i, P i → X a)
    (la : ∀ a, Layout I (slack G) (cap t G)
      (fun _ => Erdos366.QuotientTerm.coordinates (basis a)) (r a) (x a) t (p a) (v a))
    (hx : ∀ a, Inputs (A a) (x a) (a₀ a) t)
    (lc : ∀ a, Γ.Local (fun _ => A a) (f a)) (zero : ∀ a, AtZero Γ (f a))
    (lg : 4 ≤ Real.log G) (he : 0 < e) (hb : 0 < batch G) (depthBound : depth t ≤ D)
    (center : Centered (radius G) (rootSector t))
    (hk : ∀ a, Fintype.card (ι a) = batch G * e) (hs : 0 ≤ s) :
    let z := fun a n i w => basis a (x a n (f a i w))
    let size := (Fintype.card κ : ℝ) * s * (batch G : ℝ) * (rootSector t).mass
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : ∀ a i, Q i → R a),
      Γ.Ext Δ j ∧
      (∀ a, Realized Δ I (fun n i => z a n i ∘ j i) t (s*marker G)
        (Set.range (basis a ∘ v a)) (y a)) ∧
      ∀ {F : κ → α → Type} [∀ a i, Finite (F a i)] [∀ a i, Ring (F a i)]
        (φ : ∀ a i, R a →+* F a i) (h : ℝ), 0 ≤ h → h ≤ s*marker G →
        ∀ q : Schedule T P (Fibre F) (rootSector t) h,
          let z' : β → ∀ i, P i → Fibre F i := fun n i x a => φ a i (z a n i x)
          let w : ∀ i, Q i → Fibre F i := fun i x a => φ a i (y a i x)
          ∃ cost, (∀ cost', Separate Γ I z' t q cost' ↔ cost' = cost) ∧
            let diff := joint q Δ j w - cost
            ∀ C : ℝ, Ready D e G C →
              |diff| ≤ Asymptotic.const u (size * (G:ℝ)^(-C)) ∧
              (0 < s → diff = Asymptotic.const u (Asymptotic.st diff) ∧
                |Asymptotic.st diff / size| ≤ (G:ℝ)^(-C)) := by
  intro z size
  have hS : 1 ≤ slack G := one_le_pow₀ (show 1 ≤ Real.log G by linarith)
  have hH : 0 ≤ cap t G := by unfold cap marker; positivity
  obtain ⟨Q,fq,nq,Δ,j,y,ext,_,realized,tests⟩ :=
    mixed_layouts (S := fun _ => slack G) (H := fun _ => cap t G)
      (s := fun _ => s) (h := fun _ => s*marker G) hd ht basis f la hx
      (fun _ => hS) (fun _ => hH) (fun _ => hs)
      (fun _ => Erdos366.BillGate.height t hs le_rfl) lc zero
  refine ⟨Q,fq,nq,Δ,j,y,ext,realized,?_⟩
  intro F _ _ φ h hh hh' q z' w
  obtain ⟨cost,uniq,bd⟩ := tests φ h hh (fun _ => hh') q
  exact ⟨cost,uniq,fun C ready => average he hb depthBound center hk hs ready bd⟩

end
end Erdos366.MixedGate
