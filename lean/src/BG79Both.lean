import BG79Tap
import BG79Mask

namespace Erdos366.ReplaceGate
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
open Erdos366.TapPrice Erdos366.GateExpansion
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q R : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T R}
    {X Y G : α → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : ∀ i, P i → X i} {y : ∀ i, Q i → Y i} {w : ∀ i, R i → Y i}
    {I B J C : Sector} {a h : ℝ}
open Erdos366.Nested (Shares)
variable {m : ∀ i, X i →+ Y i →+ G i}

def shortfall (Γ : Ctx T P) (Δ : Ctx T Q) (I J : Sector)
    (m : ∀ i, X i →+ Y i →+ G i) (x : ∀ i, P i → X i) (y : ∀ i, Q i → Y i) (h : ℝ) :=
  volume T J G h - rate Γ Δ (Probe.mask (I := I) J 0 (up h)) m x y

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
theorem rev (Γ : Ctx T P) (Δ : Ctx T Q) (I J : Sector)
    (m : ∀ i, X i →+ Y i →+ G i) (x : ∀ i, P i → X i) (y : ∀ i, Q i → Y i) (h : ℝ) :
    shortfall Δ Γ I J (fun i => (m i).flip) y x h = shortfall Γ Δ I J m x y h := by
  unfold shortfall rate
  apply congrArg (volume T J G h - ·)
  exact (Γ.iso_swap Δ).inc (raw (Probe.mask J 0 (up h) : Probe T I G)) (fun i t => m i (x i t.1) (y i t.2))

theorem transmit (g : Between B J C) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (m : ∀ i, X i →+ Y i →+ G i) (hh : 0 ≤ h)
    (share : ∀ s t, Equilibrium B J C s t → 1/3 ≤ t)
    (hx : Floor Γ B x) (hy : Floor Δ C y) (hw : Floor Ξ C w) :
    shortfall Γ Δ I J m x y h ≤ shortfall Γ Ξ I J m x w h + gap Δ C y (3*h) := by
  have e := replace_one (raise (T := T) g l r j m hh share) (Γ := Γ) (Δ := Δ) (Ξ := Ξ)
    (x := x) (y := y) (w := w) hx hy hw
  rw [ordinary hy.1,tariff T C Y (by positivity)] at e
  unfold shortfall gap charge
  generalize volume T J G h = v
  apply sub_le_iff_le_add.mpr
  have step {a b c d : Asymptotic u} (q : a+b ≤ c+d) : v ≤ v-a+(d-b)+c := by
    calc
      v = (v-a-b) + (a+b) := by abel
      _ ≤ (v-a-b) + (c+d) := add_le_add le_rfl q
      _ = _ := by abel
  exact step e

theorem weights (g : Shares B C J) {s t : ℝ} (e : Equilibrium B J C s t) :
    1/3 ≤ s ∧ 1/3 ≤ t := by
  obtain ⟨_,_,st,l,hl,u,hu,r,hr,k⟩ := e
  have d : 0 < r-l := by linarith [hl.2,hr.1,g.1,g.2.1,J.lt]
  have eq : (r-u)/(r-l) = s := by rw [div_eq_iff d.ne']; nlinarith [congrArg (· * r) st,congrArg (· * l) st]
  have eq' : (u-l)/(r-l) = t := by rw [div_eq_iff d.ne']; nlinarith [congrArg (· * r) st,congrArg (· * l) st]
  simpa only [eq,eq'] using g.2.2 l hl u hu r hr

theorem two_inputs {S : α → Type} [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    {Θ : Ctx T S} {v : ∀ i, S i → X i}
    (g : Shares B C J) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (m : ∀ i, X i →+ Y i →+ G i) (hh : 0 ≤ h)
    (hx : Floor Γ B x) (hy : Floor Δ C y) (hv : Floor Θ B v) (hw : Floor Ξ C w) :
    shortfall Γ Δ I J m x y h ≤ shortfall Θ Ξ I J m v w h +
        gap Γ B x (3*h) + gap Δ C y (3*h) := by
  have f : Forward B J C := ⟨g.1,g.2.1⟩
  have a := transmit (.inl f) l r j m hh (fun _ _ e => (weights g e).2) hx hy hw
  have b := transmit (.inr f) r l j (fun i => (m i).flip) hh
    (fun _ _ e => (weights g (equilibrium_flip e)).1) hw hx hv
  rw [rev,rev] at b
  exact a.trans (add_le_add b le_rfl)

end
end Erdos366.ReplaceGate
