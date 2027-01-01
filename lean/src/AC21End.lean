import AC21Read

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y D : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  [Finite D] [AddCommGroup D]
  (b t : Plane) (f : D →+ X) (r : X →+ Y)
local notation "Obs" => Probe S I
local notation "PX" => Probe S I (fun _ => X)
local notation "PD" => Probe S I (fun _ => D)
local notation "PY" => Probe S I (fun _ => Y)

open NumberField
variable {E : Type} [Field E] [NumberField E] {P d n : ℕ} [NeZero P] [NeZero n] [NeZero d]
  {α : Type} [Fintype α] {δ : Type}

open Erdos366.Diagonal
variable {ε : Type} {v s P₀ : ℕ} [NeZero v] [NeZero s] [NeZero P₀]
  (U H : Plane) (hd : d ∣ n) (hv : v ∣ n) (hs : s ∣ n)
  (c : ℕ) (hp : P = P₀*c) (hc : Nat.Coprime c v) (hv' : P₀*v ∣ P*n)
  (a : δ → α → 𝓞 E) (l : List δ) (g : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε)
  (J : Probe S I (fun _ => α → ModO E d))
  (hb : ∀ z ∈ I, temp z b ≤ temp z U)
  (ht : ∀ z ∈ I, temp z U ≤ temp z H)
  (hw : ∀ j ∈ k, ∀ z ∈ I, temp z b ≤ temp z (w j))
  (hu : ∀ j ∈ k, ∀ z ∈ I, temp z (w j) ≤ temp z U)
  (hj : J ≤ Probe.tap H)

local notation "bb" => known S I b H (coord α (red E (dvd_mul_right P n)))
local notation "MM" => J.pull b (fun _ => coord α (red E (dvd_mul_of_dvd_right hd P)))
local notation "AA" => graph S I b U hv' a l g w k
local notation "TT" => known S I b U (coord α (red E (mul_dvd_mul_left P hs)))
local notation "mm" => J.pull b (fun _ => coord α (red E hd))
local notation "aa" => graph S I b U hv a l g w k
local notation "tt" => known S I b U (coord α (red E hs))
local notation "via" => (fun _ : ι => coord α (embed E P n))
local notation "scaleP" => (times (fun _ => α → ModO E n) P)

include hb ht hw hu hp hc hj in
/-- Reduction of the two remaining overlap questions to a single unscaled
annihilation test and a conditional capacity increment. -/
theorem after_killing
    (stable : J.pull b (times (fun _ => α → ModO E d) P) ≤ J)
    (kill : (mm ⊓ Probe.tap U).pull b (times (fun _ => α → ModO E n) s) ≤ Probe.tap b) :
    triple bb MM AA TT = pair bb MM AA ∧
    (triple bb MM AA TT).cap b - (bb).cap b =
      ((mm).pull b scaleP).cap b - ((((mm).pull b scaleP) ⊔ aa).cap b - (aa).cap b) := by
  have hh : ∀ z ∈ I, temp z b ≤ temp z H := fun z hz => (hb z hz).trans (ht z hz)
  have seq := coord_seq α (mod_sequence E P n)
  obtain ⟨hm,ha,hT⟩ := bounded b U H hd hs hv' a l g w k J hb ht hu hj
  have low : (mm).pull b scaleP ⊓ aa ≤ tt :=
    digits b U P hs mm aa hb (stable_pull _ stable) (graph_upper b U hv a l g w k hb hu) kill
  have last : (MM).pull b via ⊓ (AA).pull b via ≤ (TT).pull b via := by
    rw [tuple_jet P hd J,graph_pull b U hv a l g w k hb hw P₀ c hp hc hv',tuple_last hs hb]
    exact low
  refine ⟨(last_iff seq hh hm ha hT).mpr last,?_⟩
  rw [remove_cost seq hh hm ha hT last,tuple_jet P hd J,
    graph_pull b U hv a l g w k hb hw P₀ c hp hc hv']

end
end Erdos366.Prefix
