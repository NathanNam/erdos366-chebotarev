import SK294Cost

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 7800000

local notation "size[" n "]" => 2*((n:ℕ)+1)

theorem rotate294 (x u v a b : ℂ) (hx : ‖x‖ < 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a*b*x‖ < 1 ∧ Q (swap292 (a*b*x)) ![a*u,b*v] = Q (swap292 x) ![u,v] := by
  have he : ‖a*b*x‖ = ‖x‖ := by rw [norm_mul,norm_mul,ha,hb,one_mul,one_mul]
  have hf : star (a*b*x)*(a*u)*(b*v) = star x*u*v := by
    have hh (z : ℂ) (hz : ‖z‖ = 1) : star z*z = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hz]
      norm_num
    rw [star_mul,star_mul]
    calc
      _ = (star a*a)*(star b*b)*(star x*u*v) := by ring
      _ = _ := by rw [hh a ha,hh b hb,one_mul,one_mul]
  refine ⟨he.trans_lt hx,?_⟩
  rw [swap292,swap292,pairQ241 _ _ _ (he.trans_lt hx),pairQ241 _ _ _ hx,hf,he,
    norm_mul,norm_mul,ha,hb,one_mul,one_mul]

structure State294 where
  x : ℂ
  u : ℂ
  v : ℂ
  inside : ‖x‖ < 1

def value294 (s : State294) := Q (swap292 s.x) ![s.u,s.v]

def spin294 (s : State294) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : State294 :=
  ⟨a*b*s.x,a*s.u,b*s.v,(rotate294 s.x s.u s.v a b s.inside ha hb).1⟩

def step294 (s : State294) (c h k : ℂ) (hc : ‖c‖ < 1) : State294 :=
  let t := (Real.sqrt (1-‖c‖^2) : ℂ)
  ⟨(s.x+star c)/(1+c*s.x),
    t*(s.u+h+s.x*star k)/(1+c*s.x),t*(s.v+k+s.x*star h)/(1+c*s.x),
    (pairStep292 _ _ s.u s.v h k s.inside hc).1⟩

theorem stepValue294 (s : State294) (c h k : ℂ) (hc : ‖c‖ < 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    value294 (step294 (spin294 s z z hz hz) c h k hc) =
      value294 s + local294 c h k +
        2 * (extra292 c (z^2*s.x) (z*s.u) (z*s.v) h k).re := by
  have hr := rotate294 s.x s.u s.v z z s.inside hz hz
  rw [value294]
  refine (pairStep292 _ _ (z*s.u) (z*s.v) h k hr.1 hc).2.trans ?_
  rw [hr.2,pow_two]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rotate294
#print axioms Erdos366.Skeleton.Neutral.State294
#print axioms Erdos366.Skeleton.Neutral.value294
#print axioms Erdos366.Skeleton.Neutral.spin294
#print axioms Erdos366.Skeleton.Neutral.step294
#print axioms Erdos366.Skeleton.Neutral.stepValue294
