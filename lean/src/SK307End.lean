import SK306End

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
open scoped BigOperators
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

def common307 (a : E) (g : Gal(E/ℚ)) : Prop :=
  ∀ r : Gal(E/ℚ), preserves306 a r → g (r a) = r (g a)

omit [IsGalois ℚ E] in
theorem fixes307 {a : E} {g : Gal(E/ℚ)} (h : common307 a g) : preserves306 a g := by
  intro r hr
  have h' : preserves306 a r := fun s hs => by rw [hr,hs]
  exact (h r h').symm.trans (congrArg g hr)

omit [IsGalois ℚ E] in
theorem mul307 {a : E} {g u : Gal(E/ℚ)} (h : common307 a g) (hu : common307 a u) :
    common307 a (g*u) := by
  intro r hr
  change g (u (r a)) = r (g (u a))
  rw [hu r hr]
  exact transport306 (fixes307 hu) (g:=g*r) (h:=r*g) (h r hr)

omit [IsGalois ℚ E] in
theorem inv307 {a : E} {g : Gal(E/ℚ)} (h : common307 a g) : common307 a g⁻¹ := by
  have power : ∀ k : ℕ, common307 a (g^k) := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact fun _ _ => rfl
    | succ k ih => rw [pow_succ]; exact mul307 ih h
  have he : g^(orderOf g - 1) = g⁻¹ := by
    suffices g^(orderOf g - 1) * g = g⁻¹ * g from mul_right_cancel this
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one, inv_mul_cancel]
  rw [← he]
  exact power _

omit [IsGalois ℚ E] in
theorem proper307 {a : E} (h : ∃ u v : Gal(E/ℚ), u (v a) ≠ v (u a)) :
    ∃ τ, ¬ common307 a τ := by
  by_contra! ha
  obtain ⟨u,v,hne⟩ := h
  exact hne (ha u v (fixes307 (ha v)))

omit [IsGalois ℚ E] in
theorem covers307 {g φ : Gal(E/ℚ)} (hy : y ≠ 0) (h : common307 (x/y) g)
    (hm : g x * φ y = g y * φ x) : common307 (x/y) φ := by
  have e : g (x/y) = φ (x/y) := by
    rw [map_div₀,map_div₀,div_eq_div_iff (map_ne_zero_iff _ g.injective |>.mpr hy)
      (map_ne_zero_iff _ φ.injective |>.mpr hy),hm,mul_comm]
  intro r hr
  exact (transport306 hr e).symm.trans ((h r hr).trans (congrArg r e))

/-- One table, independent of the direction of potential excess. -/
def outside307 (a : E) (D : Mesh) (φ : Gal(E/ℚ)) (m : ℕ) : ℕ :=
  if common307 a φ then 0 else order221 D m

theorem mass307 (hn : 0 < n) (he : Even n) (hD : partition d D)
    (hc : ∃ u v : Gal(E/ℚ), u (v (x/y)) ≠ v (u (x/y))) :
    2/3 ≤ target249 D (outside307 (x/y) D) := by
  obtain ⟨τ,hτ⟩ := proper307 hc
  let F (φ : Gal(E/ℚ)) : ℝ := ∑ m ∈ Finset.range D.N,
    (outside307 (x/y) D φ m : ℝ) * (1/D.z m - 1/D.z (m+1))
  have hf (φ : Gal(E/ℚ)) : F φ = if common307 (x/y) φ then 0 else 4/3 := by
    by_cases h : common307 (x/y) φ
    · simp [F,outside307,h]
    · simp only [F,outside307,ite_eq_right h]
      exact mesh221 d D hn he hD
  have hpair (φ : Gal(E/ℚ)) : (4:ℝ)/3 ≤ F φ + F (φ*τ) := by
    rw [hf,hf]
    split
    · rename_i h
      have hh : ¬common307 (x/y) (φ*τ) := fun e =>
        hτ (by simpa only [inv_mul_cancel_left] using mul307 (inv307 h) e)
      rw [ite_eq_right hh,zero_add]
    · split <;> norm_num
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun φ _ => hpair φ)
  have hs' : (∑ φ, F (φ*τ)) = ∑ φ, F φ := Equiv.sum_comp (Equiv.mulRight τ) F
  rw [Finset.sum_add_distrib, hs', Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, nsmul_eq_mul] at hs
  have hk : 0 < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  change 2/3 ≤ (∑ φ, F φ) / (Module.finrank ℚ E : ℝ)
  rw [le_div_iff₀ hk]
  linarith only [hs]

omit [IsGalois ℚ E] in
theorem below307 {g : Gal(E/ℚ)} (hy : y ≠ 0) (hg : common307 (x/y) g)
    (s ρ : ℝ) (v : FinPlace E) :
    quota249 D (outside307 (x/y) D) s ρ v ≤ quota249 D (off249 x y D g) s ρ v := by
  simp only [quota249,constQ200]
  split
  · rw [outside307,off249]
    split
    · exact Nat.zero_le _
    rename_i hh
    rw [ite_eq_right (fun h => hh (covers307 hy hg h))]
  exact le_rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common307
#print axioms Erdos366.Skeleton.Neutral.fixes307
#print axioms Erdos366.Skeleton.Neutral.mul307
#print axioms Erdos366.Skeleton.Neutral.inv307
#print axioms Erdos366.Skeleton.Neutral.proper307
#print axioms Erdos366.Skeleton.Neutral.covers307
#print axioms Erdos366.Skeleton.Neutral.outside307
#print axioms Erdos366.Skeleton.Neutral.mass307
#print axioms Erdos366.Skeleton.Neutral.below307
