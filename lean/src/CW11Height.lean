import CW11Recode

namespace Erdos366.DigitLifts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
open NumberField Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith
open Erdos366.DigitPrice Erdos366.PacketFamily Erdos366.MarkerFee
open Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.LeafScale Erdos366.SplitDigits
open Erdos366.RestoreGate Erdos366.LinearGate

variable {E : Type} [Field E] [NumberField E] {β K X Y : Type}
    [Fintype β] {G : ℕ} {tag : β → Sector} {A : Env X} {B : Env Y}

/-- Includes all letters on all leaves, including leaves that have no old marker. -/
def Envelope (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (H : ℝ) : Prop :=
  ∀ a l (z : ↥((ds a).L l)) i (σ : E →+* ℂ), ‖σ (z.val i)‖ ≤ exp H

def Generators (m : β → Multiplier E) (D : ℝ) : Prop :=
  ∀ l (σ : E →+* ℂ), ‖σ (m l).value‖ ≤ exp D

def nextHeight (E : Type) [Field E] [NumberField E] (p : ℕ) (H D : ℝ) :=
  max (H+D) (log (fieldCost E * p)) + log 2

variable {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
    {ns : K → Erdos366.TwoCuts.Leaves E G tag B}
    {m : β → Multiplier E} {H D : ℝ}

theorem envelope_of_input (h : ∀ a l, (ds a).a l ≤ H) : Envelope ds H :=
  fun a l z i σ => ((ds a).hl l z i σ).trans (exp_le_exp.mpr (h a l))

theorem envelope_mono (h : Envelope ds H) {H' : ℝ} (le : H ≤ H') : Envelope ds H' :=
  fun a l z i σ => (h a l z i σ).trans (exp_le_exp.mpr le)

theorem all_markers (h : Envelope ds H) (R : K → List (Entry β E)) : Heights ds R H :=
  fun a r _ x i σ => h a r.leaf ((ds a).f x r.leaf) i σ

theorem fresh_envelope [Fintype K] (h : Envelope ds H) :
    Envelope (Erdos366.PacketCosts.fresh ds) H :=
  fun a l z i σ => h a l z i σ

/-- No generator size estimate is inferred from divisibility. -/
theorem coordinate_bound (r : Multiplier E) {p : ℕ} (hp : 0 < p)
    (hd : r.value ∣ (p : 𝓞 E)) (x : 𝓞 E) (u : Residue r) (σ : E →+* ℂ)
    (hx : ‖σ x‖ ≤ exp H) (hr : ‖σ r.value‖ ≤ exp D) :
    ‖σ (↑(r.value * x + boundedDigit r u) : E)‖ ≤ exp (nextHeight E p H D) := by
  let φ := σ.comp (algebraMap (𝓞 E) E)
  have h₁ : ‖φ r.value * φ x‖ ≤ exp (H+D) := by
    rw [norm_mul,add_comm,exp_add]
    exact mul_le_mul hr hx (norm_nonneg _) (exp_pos _).le
  have pos : 0 < fieldCost E * (p : ℝ) :=
    mul_pos (lt_of_lt_of_le zero_lt_one (fieldCost_ge E)) (by exact_mod_cast hp)
  have h₂ : ‖φ (boundedDigit r u)‖ ≤ exp (log (fieldCost E * p)) := by
    rw [exp_log pos]
    exact digit_bound r hp hd u σ
  change ‖φ (r.value * x + boundedDigit r u)‖ ≤ _
  rw [map_add,map_mul,nextHeight,exp_add,exp_log (by norm_num : (0:ℝ) < 2),mul_two]
  exact (norm_add_le _ _).trans (add_le_add
    (h₁.trans (exp_le_exp.mpr (le_max_left _ _))) (h₂.trans (exp_le_exp.mpr (le_max_right _ _))))

/-- The actual image alphabet, as a property independent of any particular laboratory. -/
def ImageOf (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (m : β → Multiplier E)
    (ns : K → Erdos366.TwoCuts.Leaves E G tag B) : Prop :=
  ∀ a l, (ns a).L l = Set.range (affineDigit (m l) ((ds a).L l))

theorem image_height (same : ImageOf ds m ns) {p : ℕ} (hp : 0 < p)
    (hd : ∀ l, (m l).value ∣ (p : 𝓞 E)) (h : Envelope ds H) (hm : Generators m D) :
    Envelope ns (nextHeight E p H D) := by
  intro a l z i σ
  obtain ⟨⟨x,u⟩,eq⟩ := (Set.ext_iff.mp (same a l) z.val).mp z.property
  rw [← eq]
  exact coordinate_bound (m l) hp (hd l) (x.val i) (u i) σ (h a l x i σ) (hm l σ)

/-- Kept with the installed packets. It supplies the next size hypothesis
even for a completely different list of markers. -/
def Propagates (ds : K → Erdos366.TwoCuts.Leaves E G tag A) (m : β → Multiplier E)
    (ns : K → Erdos366.TwoCuts.Leaves E G tag B) : Prop :=
  ∀ {v : FinPlace E} {ξ ε M : ℝ} {R : List (Entry β E)} {c : β → ℝ},
    Step v ξ G R c ε M m → ∀ {H D : ℝ}, Envelope ds H → Generators m D →
      let H' := nextHeight E v.resPrime.val H D
      Envelope ns H' ∧ ∀ R' : K → List (Entry β E), Heights ns R' H'

theorem propagate (same : ImageOf ds m ns) : Propagates ds m ns := by
  intro v ξ ε M R c step H D old gen
  have z := image_height same v.resPrime.property.pos (prime_factor step) old gen
  exact ⟨z, all_markers z⟩

end
end Erdos366.DigitLifts
