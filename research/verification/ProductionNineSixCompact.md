# Compact replay on the current nine-hit table

[ProductionNineSixCompact.lean](ProductionNineSixCompact.lean) checks the
stride-12 branch starting at offsets `[0,6]`. The proof validates compact
instructions and 18 exact children, then derives the reference
first-offset verifier's Boolean result. It is an alternate compact
replay of one branch already covered by the ordinary nine-hit
verification, not a new proof of the table's arithmetic.

The packed table comes from the small native exporter at revision
`fa6f92949331cd0a15aa9ac79a57be1bbfe96fe3`: raw data SHA-256
`089cba5eb65eedb2a62b161aa8a1a545e8de9cdb0d914c4770226927eb5cf613`,
80,676 allowed translated triples. The verifier checked the 93
fixed-pair coloring certificates against those Booleans. The ordinary
branch visited 342 nodes and made 1,583 row probes in the measured
reference replay; the compact alternate visited 222 and checked 1,201
row probes including coloring. Producing the coloring certificates
cost more probes than the ordinary reference on this example.

To replay after building the Lean project:

```sh
cd lean
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true \
  ../research/verification/ProductionNineSixCompact.lean
```

The strict run took about 28 seconds and 2.1 GiB. This is opt-in,
outside the default proof workflow. It does not certify the small
table's arithmetic or any part of the current 21-hit search.
