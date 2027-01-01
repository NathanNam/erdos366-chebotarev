import SK1446End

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


open SectorTap
open scoped NumberField
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    {c : Cut} {d : ℝ}

def reduce1447 (m : ℕ) : 𝓞 ℚ →+ ZMod m :=
  (Int.castRingHom (ZMod m)).toAddMonoidHom.comp Rat.ringOfIntegersEquiv.toAddMonoidHom

theorem inj1447 {s : Set (𝓞 ℚ)} (hs : s.Finite) :
    ∀ᶠ m : ℕ in atTop, Set.InjOn (reduce1447 m) s := by
  let R := Rat.ringOfIntegersEquiv
  have h (a b : 𝓞 ℚ) : ∀ᶠ m : ℕ in atTop, reduce1447 m a = reduce1447 m b → a = b := by
    filter_upwards [eventually_gt_atTop (R b - R a).natAbs] with m hm he
    have hz := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff (R a) (R b) m).mp he)
    exact R.injective (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hz
      (by simpa using hm))).symm
  let : Finite (↥s) := hs
  filter_upwards [eventually_all.mpr fun a : ↥s =>
    eventually_all.mpr fun b : ↥s => h a b] with m he
  exact fun a ha b hb => he ⟨a,ha⟩ ⟨b,hb⟩

theorem decode1447 {a b : W.Val (fun _ => 𝓞 ℚ)}
    (hd : W.HasTapMod c d 0 (a - b))
    (ht : W.Typed c.J b) (hf : W.At 0 b) {m : ι → ℕ} [∀ i, NeZero (m i)]
    (hi : ∀ᶠ i in u, Set.InjOn (reduce1447 (m i)) (Set.range (b i)))
    (ha : W.Has (Probe.mask (I := c.I) c.J 0 (up d))
      (fun i w => reduce1447 (m i) (a i w))) :
    W.HasTapMod c d 0 a := by
  have hb : W.Has (Probe.mask (I := c.I) c.J 0 (up d))
      (fun i w => reduce1447 (m i) (b i w)) :=
    (ha.sub (hd.send_exact (fun i => reduce1447 (m i)))).congr
      (.of_forall fun _ => by ext; simp)
  have h : W.At (up d) b :=
    (World.at_of_mask c.le (ht.map _) hb).of_factors (hi.mono fun _ h i j =>
      h (Set.mem_range_self i) (Set.mem_range_self j))
  simpa using hd.add (World.hasTapMod_of_at (ht.mono c.le) hf h (by simp))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reduce1447
#print axioms Erdos366.Skeleton.Neutral.inj1447
#print axioms Erdos366.Skeleton.Neutral.decode1447
