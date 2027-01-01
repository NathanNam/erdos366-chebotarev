import BE78Warm

namespace Erdos366.ForestGate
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α β δ V : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B C J : Sector} {v : V} {d : β → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : β → ℝ} {tag : β → Sector} {l r : Tree β δ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {z : ∀ i, P i → R i} {w : ℕ → ∀ i, P i → F i}
variable [Fintype β] [Fintype V] [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

/-- Construct the complete family of partial products by induction on the
tree. A node uses both actual child arrays, each restricted to its own sector. -/
theorem build {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (ho : Situated I r) (lab : labels tag r) (ext : (warm T tag A d |s| s).Ext Γ e)
    (k : ℕ) (m : β → ℕ) (f : ∀ b, ℕ → ∀ i, Words A (d b) → R i) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u)
      (y : Sheet Q R (layout k m r)),
      FreePath Γ Δ j b ∧ Floor Δ (rootSector r) y ∧
      Built Δ I k m (feedDigits f (fun i => e i ∘ j i)) r y := by
  induction r generalizing P with
  | leaf B a =>
    obtain rfl := (show B = tag a from lab)
    exact ⟨P,_,_,Γ,fun _ => id,0,table k m (feedDigits f e) a,.start,starts ext a k m f,rfl⟩
  | node J g l r il ir =>
    obtain ⟨Q,_,_,Δ,j,_,y,p,fy,hy⟩ := il ho.2.2.1 lab.1 ext
    obtain ⟨Q',_,_,Ξ,i,_,z,p',fz,hz⟩ := ir ho.2.2.2 lab.2 (ext.trans (extends_free p))
    let a := fun n => y n ∘ i n
    have fa : Floor Ξ (rootSector l) a := floor_pull (x := y) fy (extends_free p')
    have fb : Floor Ξ I z := by
      refine ⟨?_,fz.2⟩
      filter_upwards [fz.1] with n hn
      exact hn.mono (ambient ho.2.2.2)
    let L := layout k m l
    let M := layout k m r
    have xy : Floor Ξ I (pairUp L M a z) :=
      DoubleGate.combine (ambient ho.2.2.1) fa fb (fun _ => tensor L M)
    obtain ⟨Q'',_,_,Λ,w,_,c,p'',hw⟩ := attach_one hc ho.1 xy
    have ha := built_pull hy ((extends_free p').trans (extends_free p''))
    have hb := built_pull hz (extends_free p'')
    refine ⟨Q'',_,_,Λ,_,_,c,compose (compose p p') p'',hw.1,?_⟩
    exact ⟨fun n => a n ∘ w n,fun n => z n ∘ w n,ha,hb,hw⟩

end
end Erdos366.ForestGate
