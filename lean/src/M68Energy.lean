import X68Source

namespace Erdos366.Gate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable {I₁ I₂ O : Sector} {C : Cut} {s t : Set ℝ}
  {h : ℝ → ℝ} {a T : ℝ} {j₁ j₂ : ℕ}

/-- Equilibria on the actual sectors, with no enlargement of the share range. -/
def Shares (I₁ I₂ O : Sector) (l₁ l₂ : ℝ) : Prop :=
  0 < l₁ ∧ 0 < l₂ ∧ l₁+l₂ = 1 ∧
    ∃ x ∈ I₁, ∃ y ∈ I₂, l₁*x + l₂*y ∈ O

def Between (I₁ I₂ O : Sector) : Prop :=
  (I₁.hi < O.lo ∧ O.hi < I₂.lo) ∨ (I₂.hi < O.lo ∧ O.hi < I₁.lo)

theorem between_swap (h : Between I₁ I₂ O) : Between I₂ I₁ O := Or.symm h

theorem outside (h : Between I₁ I₂ O) {x : ℝ} (hx : x ∈ I₁) (hz : x ∈ O) : False := by
  rcases h with h|h
  · exact (hx.2.trans_lt h.1).not_ge hz.1
  · exact (hz.2.trans_lt h.2).not_ge hx.1

theorem shares_swap {u v : ℝ} (h : Shares I₁ I₂ O u v) : Shares I₂ I₁ O v u := by
  obtain ⟨hu,hv,ha,x,hx,y,hy,hm⟩ := h
  exact ⟨hv,hu,(add_comm ..).trans ha,y,hy,x,hx,by rwa [add_comm]⟩

theorem shares_of_radii (h : Between I₁ I₂ O)
    {x y z r₁ r₂ : ℝ} (hx : x ∈ I₁) (hy : y ∈ I₂) (hz : z ∈ O)
    (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (hr : 0 < r)
    (ha : r₁+r₂ = r) (hd : r₁*x+r₂*y = r*z) :
    Shares I₁ I₂ O (r₁/r) (r₂/r) := by
  have h₁' : 0 < r₁ := by
    refine h₁.lt_of_ne (fun e => ?_)
    rw [← e,zero_add] at ha
    rw [← e,zero_mul,zero_add,ha] at hd
    exact outside (between_swap h) hy ((mul_left_cancel₀ hr.ne' hd).symm ▸ hz)
  have h₂' : 0 < r₂ := by
    refine h₂.lt_of_ne (fun e => ?_)
    rw [← e,add_zero] at ha
    rw [← e,zero_mul,add_zero,ha] at hd
    exact outside h hx ((mul_left_cancel₀ hr.ne' hd).symm ▸ hz)
  refine ⟨div_pos h₁' hr,div_pos h₂' hr,by rw [← add_div,ha,div_self hr.ne'],x,hx,y,hy,?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,hd,mul_div_cancel_left₀ _ hr.ne']
  exact hz

/-- A one-sided equilibrium inequality on all positive radii is exactly the
upstream energy condition with a floor tap on the second side. -/
theorem energy_iff (hsep : Between I₁ I₂ O) :
    EnergyLe I₁ I₂ O f (fun _ => 0) h ↔
      ∀ u v, Shares I₁ I₂ O u v → ∀ r, 0 < r → r*h r ≤ (u*r)*f (u*r) := by
  constructor
  · intro he u v hu r hr
    obtain ⟨hu,hv,ha,x,hx,y,hy,hz⟩ := hu
    have ht := he x hx y hy _ hz (u*r) (v*r) r (mul_pos hu hr).le (mul_pos hv hr).le
      hr (by rw [← add_mul,ha,one_mul]) (by ring)
    simpa only [mul_zero,add_zero] using ht
  · intro he x hx y hy z hz r₁ r₂ r h₁ h₂ hr ha hd
    have hs := shares_of_radii hsep hx hy hz h₁ h₂ hr ha hd
    simpa only [div_mul_cancel₀ _ hr.ne',mul_zero,add_zero] using he _ _ hs _ hr

end
end Erdos366.Gate
