.PHONY: formal
formal:
	lake build TidalGravity
	lake env lean -DwarningAsError=true Audit.lean
