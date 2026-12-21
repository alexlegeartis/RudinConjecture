# A diagnostic beyond the 01211 height cap

`Pilot01211NextOdd.lean` checks the modular certificate for the
literal index 71, all eight scales and both directions. The masks
allow at most six positions in 0 through 96, so the signed step
ratio at index 71 cannot yield nine square hits there.

This is outside the conditional production index cap 69 and does
not replace it. The result concerns the literal signed step ratio,
not proof that each rational point is in an abstract group orbit.
Replay with the built project's `StrongRudin.PilotModBridge` and
`StrongRudin.Pilot01211ScaledSieve` available on LEAN_PATH.
