import AP76Gate
import AP76End

namespace Erdos366.CascadeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

/-- The two cuts needed to retain one intermediate sector. -/
structure Plan where
  r : ℕ
  q : ℕ
  mid : Sector
  drop₁ : Sector
  drop₂ : Sector
  p₁ : Plane
  p₂ : Plane
  d₁ : ℝ
  d₂ : ℝ

def Ready (p : Plan) (I J : Sector) (Y S H : ℝ) : Prop :=
  I.Bisect p.mid p.drop₁ ∧ p.mid.Bisect J p.drop₂ ∧
    Sites Y S H p.r I p.mid p.drop₁ p.p₁ p.d₁ ∧
    Sites (Y+S) S H p.q p.mid J p.drop₂ p.p₂ p.d₂

theorem plan_exists {B C I J : Sector} {Y S H : ℝ}
    (l : B ≤ I) (r : C ≤ I) (g : Shares B C J)
    (hY : 0 ≤ Y) (hS : 1 ≤ S) (hH : 0 ≤ H) :
    ∃ p : Plan, Ready p I J Y S H := by
  obtain ⟨U,K,V,m,n⟩ := interior l r g
  obtain ⟨r,q,h⟩ := both_sites hY hS hH
  obtain ⟨P,d,Q,e,h₁,h₂⟩ := h I U K J V m n
  exact ⟨⟨r,q,U,K,V,P,Q,d,e⟩,m,n,h₁,h₂⟩

theorem retained {p : Plan} {I J : Sector} {Y S H : ℝ} (hp : Ready p I J Y S H) :
    J ≤ I := hp.2.1.left_le.trans hp.1.left_le

abbrev Stage (p : Plan) (X ι : Type) := Space X ι p.r p.q

variable {X ι : Type} [Fintype ι] [DecidableEq ι]
def env (p : Plan) (A : Env X) (J : Sector) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  scene A p.mid p.drop₁ J p.drop₂ ι p.r p.q

def previous (p : Plan) (X ι : Type) (w : Stage p X ι) := w.1.1

theorem project (p : Plan) (A : Env X) (J : Sector) (ι : Type) [Fintype ι]
    [DecidableEq ι] : (env p A J ι).Local A (previous p X ι) :=
  fun _ _ _ h => h.1.1

end
end Erdos366.CascadeGate
