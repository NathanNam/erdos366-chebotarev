import AC21Graph
import AC21Kill
import AC21StableJoin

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

include hb ht hu hj in
theorem bounded :
    MM ≤ Probe.tap H ∧ AA ≤ Probe.tap H ∧ TT ≤ Probe.tap H := by
  have hh : ∀ z ∈ I, temp z b ≤ temp z H := fun z hz => (hb z hz).trans (ht z hz)
  exact ⟨(Probe.pull_mono _ hj).trans (below _ hh),
    (graph_upper b U hv' a l g w k hb hu).trans (Probe.tap_mono ht),
    (below _ hb).trans (Probe.tap_mono ht)⟩

include hb ht hw hu hp hc hj in
/-- Both equalities of Spectral (B6remove). J is any reading at
a common precision, including a join of coordinate jets. -/
theorem B6remove :
    (pair bb MM AA).pull b via = (mm).pull b scaleP ⊓ aa ∧
    (triple bb MM AA TT).pull b via = (pair bb MM AA).pull b via ⊓ tt := by
  have hh : ∀ z ∈ I, temp z b ≤ temp z H := fun z hz => (hb z hz).trans (ht z hz)
  have seq := coord_seq α (mod_sequence E P n)
  obtain ⟨hm,ha,hT⟩ := bounded b U H hd hs hv' a l g w k J hb ht hu hj
  rw [remove_prefix seq hh hm ha hT,remove_pair seq hh hm ha,
    tuple_jet P hd J,graph_pull b U hv a l g w k hb hw P₀ c hp hc hv',tuple_last hs hb]
  exact ⟨rfl,rfl⟩

end
end Erdos366.Prefix
