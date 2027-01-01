import W68Source

namespace Erdos366.Scale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus

variable {ι : Type} {U : Ultrafilter ι} {S : Series U} {I : Sector}
variable {R T : Type} [CommRing R] [CommRing T] [Finite R] [Finite T] (π : R →+* T)

/-- A bounded probe supplied on the kernel descends through a surjective
reduction. The pushed probe has the same length, so no ceiling tap is needed. -/
theorem descend (hs : Function.Surjective π) (P : BProbe S I (fun _ => R))
    (hk : ∀ (Ω : World S) (x : Ω.Val (fun _ => R)),
      Ω.Has (Probe.tap 0 : Probe S I (fun _ => R)) x →
      (∀ i ω, π (x i ω) = 0) → Ω.Has P.raw x) :
    ∃ Q : BProbe S I (fun _ => T), Q.pull (fun _ => π.toAddMonoidHom) = P := by
  let f := fun (_ : ι) => π.toAddMonoidHom
  have hf : ∀ i, Function.Surjective (f i) := fun _ => hs
  have hfloor := Probe.tap_le_push hf P.floor
  have he : (P.raw.push f).pull 0 f = P.raw := by
    refine le_antisymm (Probe.pull_push_le hf P.floor) (Probe.le_iff.mpr fun Ω x hx => ?_)
    obtain ⟨ht,hy⟩ := World.has_pull.mp hx
    obtain ⟨y,hy,hxy⟩ := (World.has_push hf).mp hy
    have hz : ∀ i ω, π ((x-y) i ω) = 0 := fun i ω => by
      rw [Pi.sub_apply,Pi.sub_apply,map_sub,sub_eq_zero]
      exact congrFun (congrFun hxy.symm i) ω
    have h := (hk Ω (x-y) (ht.sub (hy.mono P.floor)) hz).add hy
    rwa [sub_add_cancel] at h
  refine ⟨⟨_,hfloor,?_⟩,BProbe.raw_injective he⟩
  have hlen := Probe.cap_pull_of_surjective f (P.raw.push f) hfloor (Eventually.of_forall hf)
  rw [he,Probe.cap_zero,Probe.cap_zero] at hlen
  rw [← hlen]
  exact P.bd

theorem commute (P : BProbe S I (fun _ => T)) (x : R) :
    (P.pull (fun _ => π.toAddMonoidHom)).pull (fun _ => AddMonoidHom.mulLeft x) =
      (P.pull (fun _ => AddMonoidHom.mulLeft (π x))).pull (fun _ => π.toAddMonoidHom) := by
  rw [BProbe.pull_pull,BProbe.pull_pull]
  exact BProbe.pull_congr _ (Eventually.of_forall fun _ y => map_mul π x y)

/-- Stability descends, even for scalars varying by index. -/
theorem descend_stable (hs : Function.Surjective π) {P : BProbe S I (fun _ => T)}
    (h : (P.pull (fun _ => π.toAddMonoidHom)).Stable) : P.Stable := by
  intro c
  choose d hd using fun i => hs (c i)
  apply (BProbe.pull_le_iff (fun _ => π.toAddMonoidHom) (Eventually.of_forall fun _ => hs)).mp
  refine le_trans ?_ (h d)
  rw [BProbe.pull_pull,BProbe.pull_pull]
  apply le_of_eq
  apply BProbe.pull_congr
  exact Eventually.of_forall fun i y => show c i * π y = π (d i * y) by rw [map_mul,hd]

theorem unit_eq (hs : Function.Surjective π) {P : BProbe S I (fun _ => T)}
    (h : (P.pull (fun _ => π.toAddMonoidHom)).Stable) (x : T) (hx : IsUnit x) :
    P.pull (fun _ => AddMonoidHom.mulLeft x) = P := by
  refine BProbe.eq_of_cap_le (descend_stable π hs h (fun _ => x))
    (BProbe.cap_pull _ _ (Eventually.of_forall fun _ y => ?_)).ge
  obtain ⟨u,rfl⟩ := hx
  exact ⟨(↑u⁻¹:T) * y,show (u:T) * ((↑u⁻¹:T) * y) = y by rw [← mul_assoc,Units.mul_inv,one_mul]⟩

end
end Erdos366.Scale
