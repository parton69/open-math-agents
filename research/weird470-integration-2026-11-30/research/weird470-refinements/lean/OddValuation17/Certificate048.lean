import OddValuation17.Certificate047

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk384 : Certificate := (P (P (P (P (P (S (State.search 425 558 167 3) chunk383) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) D) D) D) D) (E (J 233 D) D)) (E (J 235 D) D)) D) (E (J 241 D) D)) (E (J 245 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) (E (J 283 D) D)) D) D) (E (J 301 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 231 D) D)) D) D) D) D) D) (E (J 247 D) D)) (E (J 249 D) D)) D) (E (J 257 D) D)) (E (J 259 D) D)) D) D) D) D) (E (J 281 D) D)) (E (J 285 D) D)) D) D) (E (J 303 D) D)) D) D) (E (J 323 D) D)) D) (E (J 339 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk384 : (State.search 425 558 157 3).Closed :=
  checkCertificate_sound cert_chunk384 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk385 : Certificate := (P (P (P (P (S (State.search 425 558 157 3) chunk384) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 231 D) D)) D) D) D) D) D) (E (J 245 D) D)) D) D) D) D) D) (E (J 263 D) D)) (E (J 267 D) D)) D) (E (J 273 D) D)) (E (J 279 D) D)) D) D) D) D) (E (J 303 D) D)) (E (J 309 D) D)) D) D) (E (J 327 D) D)) D) D) (E (J 351 D) D)) D) (E (J 371 D) D)) D) D) (E (J 405 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) (E (J 281 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 311 D) D)) (E (J 317 D) D)) D) D) (E (J 337 D) D)) D) D) (E (J 363 D) D)) D) (E (J 383 D) D)) D) D) (E (J 421 D) D)) D) D) (E (J 471 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk385 : (State.search 425 558 149 3).Closed :=
  checkCertificate_sound cert_chunk385 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk386 : Certificate := (P (P (P (P (P (P (S (State.search 425 558 149 3) chunk385) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) (E (J 245 D) D)) D) D) (E (J 251 D) D)) D) (E (J 257 D) D)) (E (J 259 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) (E (J 283 D) D)) D) D) D) D) D) (E (J 309 D) D)) (E (J 313 D) D)) D) (E (J 325 D) D)) (E (J 331 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 373 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 439 D) D)) D) (E (J 469 D) D)) D) D) (E (J 527 D) D)) D) D) (E (J 609 D) D)) (E (J 643 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 249 D) D)) (E (J 251 D) D)) D) D) (E (J 259 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) (E (J 273 D) D)) D) D) D) D) D) (E (J 293 D) D)) D) D) D) D) D) (E (J 319 D) D)) (E (J 325 D) D)) D) (E (J 337 D) D)) (E (J 343 D) D)) D) D) D) D) (E (J 379 D) D)) (E (J 389 D) D)) D) D) (E (J 421 D) D)) D) D) (E (J 461 D) D)) D) (E (J 493 D) D)) D) D) (E (J 559 D) D)) D) D) (E (J 649 D) D)) (E (J 689 D) D)) D) D) D) D) (E (J 1029 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk386 : (State.search 425 558 137 3).Closed :=
  checkCertificate_sound cert_chunk386 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk387 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 261 D) D)) D) D) D) D) (E (J 273 D) D)) (E (J 275 D) D)) D) D) (E (J 283 D) D)) D) (E (J 289 D) D)) (E (J 293 D) D)) D) (E (J 299 D) D)) D) D) D) D) D) (E (J 325 D) D)) D) D) D) D) D) (E (J 357 D) D)) (E (J 363 D) D)) D) (E (J 379 D) D)) (E (J 387 D) D)) D) D) D) D) (E (J 435 D) D)) (E (J 447 D) D)) D) D) (E (J 489 D) D)) D) D) (E (J 543 D) D)) D) (E (J 591 D) D)) D) D) (E (J 685 D) D)) D) D) (E (J 827 (P D (E D D))) D)) (E (J 893 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk387 : (State.search 55675 73656 141 2).Closed :=
  checkCertificate_sound cert_chunk387 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk388 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 265 D) D)) D) D) (E (J 271 D) D)) D) D) (E (J 277 D) D)) D) D) D) D) (E (J 291 D) D)) (E (J 295 D) D)) D) D) (E (J 303 D) D)) D) (E (J 311 D) D)) (E (J 315 D) D)) D) (E (J 323 D) D)) D) D) D) D) D) (E (J 351 D) D)) D) D) D) D) D) (E (J 391 D) D)) (E (J 399 D) D)) D) (E (J 415 D) D)) (E (J 425 D) D)) D) D) D) D) (E (J 485 D) D)) (E (J 499 D) D)) D) D) (E (J 553 D) D)) D) D) (E (J 625 D) D)) D) (E (J 687 D) D)) D) D) (E (J 819 D) D)) D) D) (E (J 1033 D) D)) (E (J 1135 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk388 : (State.search 53975 71424 149 2).Closed :=
  checkCertificate_sound cert_chunk388 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk389 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 313 D) D)) D) D) D) D) (E (J 325 D) D)) (E (J 327 D) D)) D) (E (J 333 D) D)) D) D) (E (J 343 D) D)) (E (J 345 D) D)) D) D) (E (J 355 D) D)) D) D) (E (J 367 D) D)) D) D) (E (J 381 D) D)) D) D) D) D) (E (J 405 D) D)) (E (J 411 D) D)) D) D) (E (J 431 D) D)) D) (E (J 445 D) D)) (E (J 453 D) D)) D) (E (J 469 D) D)) D) D) D) D) D) (E (J 533 D) D)) D) D) D) D) D) (E (J 629 D) D)) (E (J 649 D) D)) D) (E (J 697 D) D)) (E (J 725 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk389 : (State.search 48025 63612 183 2).Closed :=
  checkCertificate_sound cert_chunk389 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk390 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 319 D) D)) D) (E (J 323 D) D)) (E (J 325 D) D)) D) (E (J 329 D) D)) D) D) D) D) D) D) (E (J 347 D) D)) D) D) D) D) (E (J 363 D) D)) (E (J 367 D) D)) D) (E (J 373 D) D)) D) D) (E (J 385 D) D)) (E (J 389 D) D)) D) D) (E (J 401 D) D)) D) D) (E (J 417 D) D)) D) D) (E (J 433 D) D)) D) D) D) D) (E (J 467 D) D)) (E (J 475 D) D)) D) D) (E (J 501 D) D)) D) (E (J 519 D) D)) (E (J 531 D) D)) D) (E (J 553 D) D)) D) D) D) D) D) (E (J 643 D) D)) D) D) D) D) D) (E (J 789 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk390 : (State.search 46325 61380 199 2).Closed :=
  checkCertificate_sound cert_chunk390 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk391 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 425 558 137 3) chunk386) D) D) (E (P (P (P (P (S (State.search 55675 73656 141 2) chunk387) (E (J 1563 D) D)) (E (J 1869 D) D)) D) D) D)) D) (E (J 131 (P (P (P (P (P (P (P (P (S (State.search 53975 71424 149 2) chunk388) D) D) D) D) (E (J 2495 D) D)) (E (J 3373 D) D)) D) D)) D)) D) D) D) D) D) D) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 48025 63612 183 2) chunk389) (E (J 915 D) D)) (E (J 969 D) D)) D) D) (E (J 1193 D) D)) D) D) (E (J 1583 D) D)) D) (E (J 2059 D) D)) D) D) (E (J 3961 D) D)) D) D) (E (J 1027723 D) D))) D)) D) (E (J 157 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 46325 61380 199 2) chunk390) (E (J 821 D) D)) D) (E (J 899 D) D)) (E (J 945 D) D)) D) D) D) D) (E (J 1297 D) D)) (E (J 1411 D) D)) D) D) (E (J 1937 D) D)) D) D) (E (J 3229 D) D)) D) (E (J 6113 D) D)) D) D)) (E (J 159 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk391 : (State.search 425 558 109 3).Closed :=
  checkCertificate_sound cert_chunk391 _ (by decide +kernel)

end OddValuation17
