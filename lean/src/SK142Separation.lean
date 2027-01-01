import SK142Fee

/-! Interface check for Spectral 12541–12546. Current bands on fixed
nominal data cannot move with G. After enlargement their common scale
can be cancelled before taking a limit. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 9000

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G H : ℕ}
  (d : Presentation x y P S L n)
  {a : Plan d G} {b : Plan d H} {i : ↥d.positiveMass}
  {l : L} {g : Gal(E/ℚ)} {I J : Band}

theorem endpointFree (ha : currentBands d a) (hi : (l,g,I) ∈ a.current i) :
    ¬ d.marked i.val l g I.hi := by
  intro hm
  obtain ⟨K,hK,h⟩ := ((ha i l g).1 I.hi (I.pos.trans I.lt)).mp hm
  obtain ⟨hlo,hhi⟩ := Band.mem_iff.mp h
  have ne : I ≠ K := fun e => hhi.ne (congrArg Band.hi e)
  rcases (ha i l g).2 I K hi hK ne with hlt | hlt
  · exact hlt.not_ge hlo
  · exact (hlt.trans I.lt).not_ge hhi.le

theorem fixedRight (ha : currentBands d a) (hb : currentBands d b)
    (hi : (l,g,I) ∈ a.current i) (hj : (l,g,J) ∈ b.current i)
    (hl : J.lo ≤ I.hi) : J.hi ≤ I.hi := by
  by_contra! h
  exact endpointFree d ha hi (((hb i l g).1 I.hi (I.pos.trans I.lt)).mpr
    ⟨J,hj,Band.mem_iff.mpr ⟨hl,h⟩⟩)

theorem fixedMarker (ha : currentBands d a) (hb : currentBands d b)
    (hi : (l,g,I) ∈ a.current i) : (l,g,I) ∈ b.current i := by
  have m := ((ha i l g).1 I.lo I.pos).mpr ⟨I,hi,I.lo_mem⟩
  obtain ⟨K,hK,h⟩ := ((hb i l g).1 I.lo I.pos).mp m
  obtain ⟨hlo,hhi⟩ := Band.mem_iff.mp h
  have eq : I.hi = K.hi := le_antisymm (fixedRight d hb ha hK hi hhi.le)
    (fixedRight d ha hb hi hK (hlo.trans I.lt.le))
  have m' := ((hb i l g).1 K.lo K.pos).mpr ⟨K,hK,K.lo_mem⟩
  obtain ⟨Q,hQ,h'⟩ := ((ha i l g).1 K.lo K.pos).mp m'
  obtain ⟨hle,hlt⟩ := Band.mem_iff.mp h'
  have same : I = Q := by
    by_contra ne
    rcases (ha i l g).2 I Q hi hQ ne with h0 | h0
    · exact h0.not_ge ((hle.trans K.lt.le).trans eq.ge)
    · exact h0.not_ge ((I.lt.le.trans eq.le).trans (fixedRight d ha hb hQ hK hlt.le))
  subst Q
  have beq : I = K := Band.ext (le_antisymm hle hlo) eq
  rwa [beq]

def margin (G : ℕ) : ℝ := Real.exp (-(Real.log G)^2)

theorem lags {r s : ℝ} (h : r < s) :
    ∀ᶠ G : ℕ in atTop, r * Real.exp (margin G) ≤ s * Real.exp (-margin G) := by
  have ht : Tendsto margin atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).comp Erdos366.LeafScale.log_top))
  have ha : Tendsto (fun G => r * Real.exp (margin G)) atTop (𝓝 r) := by
    simpa using ht.rexp.const_mul r
  have hb : Tendsto (fun G => s * Real.exp (-margin G)) atTop (𝓝 s) := by
    simpa using ht.neg.rexp.const_mul s
  exact (ha.eventually_lt hb h).mono fun _ hk => hk.le

theorem separated (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∀ᶠ G : ℕ in atTop, currentSeparated d (q G) := by
  obtain ⟨_,_,_,ht⟩ := hg.1
  have he : ∀ᶠ G : ℕ in atTop, currentBands d (q G) := ht.mono fun _ h => h.1
  obtain ⟨N,hN⟩ := he.exists
  have single : ∀ᶠ G : ℕ in atTop, ∀ i, ∀ z ∈ (q N).current i, ∀ w ∈ (q N).current i,
      z.2.2.hi < w.2.2.lo →
        z.2.2.hi * Real.exp (margin G) ≤ w.2.2.lo * Real.exp (-margin G) := by
    refine eventually_all.mpr fun j => (eventually_all_finset _).mpr fun z _ =>
      (eventually_all_finset _).mpr fun w _ => ?_
    by_cases h : z.2.2.hi < w.2.2.lo
    · exact (lags h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ hc => False.elim (h hc)
  filter_upwards [he,single] with G hG hs
  intro j l g I J hi hj ne
  have pos : 0 ≤ share d l * (q G).κ₀ :=
    mul_nonneg (by unfold share; positivity) (q G).pos.le
  have hI := fixedMarker d hG hN hi
  have hJ := fixedMarker d hG hN hj
  rcases (hG j l g).2 I J hi hj ne with hl | hl
  · left
    change share d l * (q G).κ₀ * I.hi * Real.exp (margin G) ≤
      share d l * (q G).κ₀ * J.lo * Real.exp (-margin G)
    rw [mul_assoc (share d l * _), mul_assoc (share d l * _)]
    exact mul_le_mul_of_nonneg_left (hs j _ hI _ hJ hl) pos
  · right
    change share d l * (q G).κ₀ * J.hi * Real.exp (margin G) ≤
      share d l * (q G).κ₀ * I.lo * Real.exp (-margin G)
    rw [mul_assoc (share d l * _), mul_assoc (share d l * _)]
    exact mul_le_mul_of_nonneg_left (hs j _ hJ _ hI hl) pos

end
end Erdos366.Skeleton.Neutral
