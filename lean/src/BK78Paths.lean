import BJ78Lift

namespace Erdos366.RecursiveGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.BinaryGate
variable {P Q D E : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D} {Ω : Ctx T E}
    {j : ∀ i, Q i → P i} {k : ∀ i, E i → D i} {b c : Asymptotic u}

theorem along_left (p : FreePath Γ Δ j b) (Ξ : Ctx T D) :
    ∃ (A : α → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Nonempty (A i))
      (Λ : Ctx T A) (l : ∀ i, A i → P i × D i) (e : ∀ i, A i ≃ (Q i × D i)),
      FreePath (Γ.prod Ξ) Λ l b ∧ (Δ.prod Ξ).Iso Λ e ∧
        ∀ i x, l i x = (j i (e i x).1,(e i x).2) := by
  induction p with
  | start => exact ⟨_,_,_,_,_,_,.start,(Γ.prod Ξ).iso_refl,fun _ _ => rfl⟩
  | @push Q G _ _ _ _ Δ j b R x _ h ih =>
    obtain ⟨A,_,_,Λ,l,e,f,a,t⟩ := ih
    have v := Δ.prod_att_left Ξ R x
    have w := a.att R (fun i z => x i z.1)
    exact ⟨_,_,_,_,_,_,.push f ((h.ext (Δ.prod_ext_left Ξ)).ext a.ext),
      v.trans w,fun i z => t i z.1⟩

theorem along_right (Γ : Ctx T P) (p : FreePath Ξ Ω k c) :
    ∃ (A : α → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Nonempty (A i))
      (Λ : Ctx T A) (l : ∀ i, A i → P i × D i) (e : ∀ i, A i ≃ (P i × E i)),
      FreePath (Γ.prod Ξ) Λ l c ∧ (Γ.prod Ω).Iso Λ e ∧
        ∀ i x, l i x = ((e i x).1,k i (e i x).2) := by
  induction p with
  | start => exact ⟨_,_,_,_,_,_,.start,(Γ.prod Ξ).iso_refl,fun _ _ => rfl⟩
  | @push E G _ _ _ _ Ω k c R x _ h ih =>
    obtain ⟨A,_,_,Λ,l,e,f,a,t⟩ := ih
    have v := Γ.prod_att_right Ω R x
    have w := a.att R (fun i z => x i z.2)
    exact ⟨_,_,_,_,_,_,.push f ((h.ext (Γ.prod_ext_right Ω)).ext a.ext),
      v.trans w,fun i z => t i z.1⟩

/-- The two terminal contexts are kept as independent factors up to an
isomorphism which commutes pointwise with both original projections. -/
theorem together (p : FreePath Γ Δ j b) (q : FreePath Ξ Ω k c) :
    ∃ (A : α → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Nonempty (A i))
      (Λ : Ctx T A) (l : ∀ i, A i → P i × D i) (e : ∀ i, A i ≃ (Q i × E i)),
      FreePath (Γ.prod Ξ) Λ l (b+c) ∧ (Δ.prod Ω).Iso Λ e ∧
        ∀ i x, l i x = (j i (e i x).1,k i (e i x).2) := by
  obtain ⟨A,_,_,Λ,l,e,f,a,t⟩ := along_left p Ξ
  obtain ⟨H,_,_,Υ,r,d,g,s,h⟩ := along_right Δ q
  obtain ⟨L,_,_,Φ,m,z,u,v,w⟩ := Erdos366.DigitMotion.replay_path a g
  refine ⟨_,_,_,_,_,_,compose f u,s.trans v,?_⟩
  intro i x
  change l i (m i x) = _
  rw [t,w,h]
  rfl

variable {R : α → Type} [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    {Θ : Ctx T R} {r : ∀ i, R i → Q i × E i} {d : Asymptotic u}

/-- If both children have supplied paths, every parent path from the
product of the two child outputs can be appended, preserving both paths. -/
theorem parent (p : FreePath Γ Δ j b) (q : FreePath Ξ Ω k c)
    (s : FreePath (Δ.prod Ω) Θ r d) :
    ∃ (A : α → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Nonempty (A i))
      (Λ : Ctx T A) (l : ∀ i, A i → P i × D i) (e : ∀ i, A i ≃ R i),
      FreePath (Γ.prod Ξ) Λ l (b+c+d) ∧ Θ.Iso Λ e ∧
        ∀ i x, l i x = (j i (r i (e i x)).1,k i (r i (e i x)).2) := by
  obtain ⟨A,_,_,Λ,l,e,f,a,t⟩ := together p q
  obtain ⟨L,_,_,Φ,m,z,v,u,w⟩ := lift_path s a
  refine ⟨_,_,_,_,_,_,compose f v,u,?_⟩
  intro i x
  change l i (m i x) = _
  rw [t,w]

end
end Erdos366.RecursiveGate
