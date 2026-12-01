import OddValuation17.Certificate140

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1128 : Certificate := (P (P (P (P (P (P (S (State.search 2635 3456 149 3) chunk1127) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) D) D) D) D) (E (J 233 D) D)) (E (J 237 D) D)) D) (E (J 243 D) D)) (E (J 245 D) D)) D) D) D) D) (E (J 265 D) D)) (E (J 269 D) D)) D) D) (E (J 283 D) D)) D) D) (E (J 301 D) D)) D) (E (J 315 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 373 D) D)) (E (J 385 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 225 D) D)) D) D) D) D) D) (E (J 239 D) D)) (E (J 243 D) D)) D) (E (J 249 D) D)) (E (J 253 D) D)) D) D) D) D) (E (J 271 D) D)) (E (J 277 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 311 D) D)) D) (E (J 325 D) D)) D) D) (E (J 353 D) D)) D) D) (E (J 387 D) D)) (E (J 401 D) D)) D) D) D) D) (E (J 497 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1128 : (State.search 2635 3456 137 3).Closed :=
  checkCertificate_sound cert_chunk1128 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1129 : Certificate := (P (P (P (P (P (S (State.search 2635 3456 137 3) chunk1128) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 229 D) D)) D) D) D) D) D) (E (J 243 D) D)) D) D) D) D) D) (E (J 261 D) D)) (E (J 263 D) D)) D) (E (J 271 D) D)) (E (J 275 D) D)) D) D) D) D) (E (J 299 D) D)) (E (J 305 D) D)) D) D) (E (J 323 D) D)) D) D) (E (J 347 D) D)) D) (E (J 365 D) D)) D) D) (E (J 399 D) D)) D) D) (E (J 445 D) D)) (E (J 463 D) D)) D) D) D) D) (E (J 595 D) D)) (E (J 633 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 235 D) D)) (E (J 237 D) D)) D) (E (J 241 D) D)) D) D) D) D) D) (E (J 257 D) D)) D) D) D) D) D) (E (J 277 D) D)) (E (J 281 D) D)) D) (E (J 291 D) D)) (E (J 295 D) D)) D) D) D) D) (E (J 323 D) D)) (E (J 329 D) D)) D) D) (E (J 351 D) D)) D) D) (E (J 379 D) D)) D) (E (J 401 D) D)) D) D) (E (J 441 D) D)) D) D) (E (J 497 D) D)) (E (J 519 D) D)) D) D) D) D) (E (J 693 D) D)) (E (J 747 D) D)) D) D) (E (J 993 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1129 : (State.search 2635 3456 127 3).Closed :=
  checkCertificate_sound cert_chunk1129 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1130 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 265 D) D)) D) D) (E (J 273 D) D)) D) D) D) D) (E (J 285 D) D)) (E (J 287 D) D)) D) D) (E (J 297 D) D)) D) (E (J 303 D) D)) (E (J 307 D) D)) D) (E (J 315 D) D)) D) D) D) D) D) (E (J 343 D) D)) D) D) D) D) D) (E (J 379 D) D)) (E (J 387 D) D)) D) (E (J 403 D) D)) (E (J 413 D) D)) D) D) D) D) (E (J 469 D) D)) (E (J 483 D) D)) D) D) (E (J 531 D) D)) D) D) (E (J 597 D) D)) D) (E (J 655 D) D)) D) D) (E (J 773 D) D)) D) D) (E (J 959 D) D)) (E (J 1047 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1130 : (State.search 297755 393984 147 2).Closed :=
  checkCertificate_sound cert_chunk1130 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1131 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 275 D) D)) (E (J 277 D) D)) D) D) (E (J 283 D) D)) D) D) (E (J 291 D) D)) D) D) (E (J 299 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 317 D) D)) D) D) (E (J 329 D) D)) D) (E (J 337 D) D)) (E (J 341 D) D)) D) (E (J 351 D) D)) D) D) D) D) D) (E (J 385 D) D)) D) D) D) D) D) (E (J 433 D) D)) (E (J 443 D) D)) D) (E (J 463 D) D)) (E (J 475 D) D)) D) D) D) D) (E (J 551 D) D)) (E (J 571 D) D)) D) D) (E (J 641 D) D)) D) D) (E (J 739 D) D)) D) (E (J 829 D) D)) D) D) (E (J 1029 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1131 : (State.search 287215 380160 157 2).Closed :=
  checkCertificate_sound cert_chunk1131 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1132 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 281 D) D)) D) D) (E (J 287 D) D)) (E (J 291 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 315 D) D)) D) D) D) D) (E (J 331 D) D)) (E (J 335 D) D)) D) D) (E (J 349 D) D)) D) (E (J 357 D) D)) (E (J 363 D) D)) D) (E (J 373 D) D)) D) D) D) D) D) (E (J 413 D) D)) D) D) D) D) D) (E (J 467 D) D)) (E (J 479 D) D)) D) (E (J 503 D) D)) (E (J 517 D) D)) D) D) D) D) (E (J 609 D) D)) (E (J 633 D) D)) D) D) (E (J 721 D) D)) D) D) (E (J 847 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1132 : (State.search 281945 373248 165 2).Closed :=
  checkCertificate_sound cert_chunk1132 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1133 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 295 D) D)) D) D) D) D) (E (J 305 D) D)) (E (J 309 D) D)) D) (E (J 313 D) D)) D) D) (E (J 321 D) D)) (E (J 325 D) D)) D) D) (E (J 333 D) D)) D) D) (E (J 343 D) D)) D) D) (E (J 355 D) D)) D) D) D) D) (E (J 377 D) D)) (E (J 381 D) D)) D) D) (E (J 399 D) D)) D) (E (J 411 D) D)) (E (J 417 D) D)) D) (E (J 431 D) D)) D) D) D) D) D) (E (J 485 D) D)) D) D) D) D) D) (E (J 561 D) D)) (E (J 579 D) D)) D) (E (J 615 D) D)) (E (J 637 D) D)) D) D) D) D) (E (J 779 D) D)) (E (J 819 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1133 : (State.search 271405 359424 179 2).Closed :=
  checkCertificate_sound cert_chunk1133 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1134 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2635 3456 127 3) chunk1129) D) D) D) D) D) D) (E (J 129 (P (P (P (P (P (P (P (P (S (State.search 297755 393984 147 2) chunk1130) D) D) D) (E (J 2107 D) D)) (E (J 2703 D) D)) D) D) (E (J 26189 D) D))) D)) D) (E (J 135 (P (P (P (P (P (P (P (P (P (P (S (State.search 287215 380160 157 2) chunk1131) D) D) (E (J 1387 D) D)) (E (J 1581 D) D)) D) D) D) D) (E (J 6559 D) D)) (E (J 20761 D) D))) D)) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 281945 373248 165 2) chunk1132) (E (J 965 D) D)) D) D) (E (J 1247 D) D)) D) D) (E (J 1817 D) D)) (E (J 2163 D) D)) D) D) D) D)) D)) D) (E (J 145 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 271405 359424 179 2) chunk1133) D) D) (E (J 973 D) D)) D) D) (E (J 1217 D) D)) D) (E (J 1481 D) D)) D) D) (E (J 2261 D) D)) D) D) (E (J 5241 D) D)) (E (J 9755 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1134 : (State.search 2635 3456 103 3).Closed :=
  checkCertificate_sound cert_chunk1134 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1135 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 313 D) D)) D) D) D) D) (E (J 325 D) D)) (E (J 327 D) D)) D) (E (J 333 D) D)) D) D) (E (J 343 D) D)) (E (J 345 D) D)) D) D) (E (J 355 D) D)) D) D) (E (J 367 D) D)) D) D) (E (J 381 D) D)) D) D) D) D) (E (J 405 D) D)) (E (J 411 D) D)) D) D) (E (J 431 D) D)) D) (E (J 445 D) D)) (E (J 453 D) D)) D) (E (J 469 D) D)) D) D) D) D) D) (E (J 533 D) D)) D) D) D) D) D) (E (J 629 D) D)) (E (J 649 D) D)) D) (E (J 697 D) D)) (E (J 725 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1135 : (State.search 266135 352512 183 2).Closed :=
  checkCertificate_sound cert_chunk1135 _ (by decide +kernel)

end OddValuation17
