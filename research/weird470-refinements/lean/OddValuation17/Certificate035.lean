import OddValuation17.Certificate034

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk280 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 3245 4320 919 2) chunk279) D) D) D) (E (J 2247 D) D)) D) (E (J 2271 D) D)) D) D) D) D) D) D) D) D) D) (E (J 2407 D) D)) D) (E (J 2437 D) D)) (E (J 2453 D) D)) D) (E (J 2485 D) D)) D) D) D) D) D) D) (E (J 2605 D) D)) D) (E (J 2641 D) D)) (E (J 2661 D) D)) D) (E (J 2699 D) D)) D) D) D) D) D) D) (E (J 2849 D) D)) D) D) D) D) (E (J 2971 D) D)) (E (J 2997 D) D)) D) (E (J 3051 D) D)) (E (J 3079 D) D)) D) D) D) D) (E (J 3227 D) D)) (E (J 3261 D) D)) D) D) D) D) D) (E (J 3471 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk280 : (State.search 3245 4320 793 2).Closed :=
  checkCertificate_sound cert_chunk280 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk281 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 3245 4320 793 2) chunk280) D) D) (E (J 3673 D) D)) D) D) D) D) D) D) (E (J 4013 D) D)) D) (E (J 4123 D) D)) D) D) D) (E (J 4369 D) D)) D) (E (J 4507 D) D)) D) D) (E (J 4731 D) D)) D) D) D) (E (J 5075 D) D)) D) (E (J 5269 D) D)) D) D) (E (J 5595 D) D)) D) D) (E (J 5971 D) D)) D) D) D) (E (J 6571 D) D)) D) D) D) D) (E (J 7541 D) D)) D) D) D) (E (J 8583 D) D)) D) D) D) D) (E (J 10427 D) D)) D) D) D) (E (J 12663 D) D)) D) D) (E (J 15149 D) D)) D) (E (J 17467 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk281 : (State.search 3245 4320 665 2).Closed :=
  checkCertificate_sound cert_chunk281 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk282 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 283 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 283 D) D)) D) (E (J 287 D) D)) D) D) (E (J 293 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 287 D) D)) (E (J 289 D) D)) D) (E (J 293 D) D)) D) D) (E (J 301 D) D)) (E (J 303 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 295 D) D)) (E (J 297 D) D)) D) (E (J 301 D) D)) D) D) (E (J 309 D) D)) (E (J 311 D) D)) D) D) (E (J 319 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 303 D) D)) (E (J 305 D) D)) D) (E (J 309 D) D)) D) D) (E (J 317 D) D)) (E (J 321 D) D)) D) D) (E (J 329 D) D)) D) D) (E (J 339 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk282 : (State.search 605 798 251 3).Closed :=
  checkCertificate_sound cert_chunk282 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk283 : Certificate := (P (P (P (P (P (P (S (State.search 605 798 251 3) chunk282) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 307 D) D)) D) D) D) D) (E (J 319 D) D)) (E (J 321 D) D)) D) (E (J 327 D) D)) D) D) (E (J 335 D) D)) (E (J 339 D) D)) D) D) (E (J 349 D) D)) D) D) (E (J 359 D) D)) D) D) (E (J 371 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 311 D) D)) D) D) D) D) (E (J 323 D) D)) (E (J 325 D) D)) D) (E (J 331 D) D)) D) D) (E (J 339 D) D)) (E (J 343 D) D)) D) D) (E (J 353 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 377 D) D)) D) D) D) D) (E (J 401 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk283 : (State.search 605 798 239 3).Closed :=
  checkCertificate_sound cert_chunk283 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk284 : Certificate := (P (P (P (P (P (S (State.search 605 798 239 3) chunk283) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 321 D) D)) D) D) D) D) (E (J 333 D) D)) (E (J 337 D) D)) D) (E (J 343 D) D)) D) D) (E (J 353 D) D)) (E (J 355 D) D)) D) D) (E (J 367 D) D)) D) D) (E (J 379 D) D)) D) D) (E (J 393 D) D)) D) D) D) D) (E (J 419 D) D)) (E (J 427 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 313 D) D)) D) D) D) D) D) D) (E (J 329 D) D)) D) D) D) D) (E (J 343 D) D)) (E (J 345 D) D)) D) (E (J 351 D) D)) D) D) (E (J 361 D) D)) (E (J 365 D) D)) D) D) (E (J 377 D) D)) D) D) (E (J 389 D) D)) D) D) (E (J 405 D) D)) D) D) D) D) (E (J 433 D) D)) (E (J 441 D) D)) D) D) (E (J 463 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk284 : (State.search 605 798 229 3).Closed :=
  checkCertificate_sound cert_chunk284 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk285 : Certificate := (P (P (P (S (State.search 605 798 229 3) chunk284) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 313 D) D)) D) (E (J 317 D) D)) D) D) D) D) D) D) (E (J 333 D) D)) D) D) D) D) (E (J 347 D) D)) (E (J 349 D) D)) D) (E (J 357 D) D)) D) D) (E (J 367 D) D)) (E (J 371 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 395 D) D)) D) D) (E (J 411 D) D)) D) D) D) D) (E (J 441 D) D)) (E (J 447 D) D)) D) D) (E (J 471 D) D)) D) (E (J 487 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 319 D) D)) (E (J 321 D) D)) D) (E (J 325 D) D)) D) D) D) D) D) D) (E (J 341 D) D)) D) D) D) D) (E (J 357 D) D)) (E (J 359 D) D)) D) (E (J 367 D) D)) D) D) (E (J 377 D) D)) (E (J 381 D) D)) D) D) (E (J 395 D) D)) D) D) (E (J 409 D) D)) D) D) (E (J 425 D) D)) D) D) D) D) (E (J 457 D) D)) (E (J 465 D) D)) D) D) (E (J 489 D) D)) D) (E (J 507 D) D)) (E (J 517 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk285 : (State.search 605 798 223 3).Closed :=
  checkCertificate_sound cert_chunk285 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk286 : Certificate := (P (P (P (P (P (P (S (State.search 605 798 223 3) chunk285) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 341 D) D)) D) (E (J 347 D) D)) (E (J 349 D) D)) D) (E (J 353 D) D)) D) D) D) D) D) D) (E (J 375 D) D)) D) D) D) D) (E (J 393 D) D)) (E (J 397 D) D)) D) (E (J 405 D) D)) D) D) (E (J 417 D) D)) (E (J 423 D) D)) D) D) (E (J 439 D) D)) D) D) (E (J 457 D) D)) D) D) (E (J 477 D) D)) D) D) D) D) (E (J 517 D) D)) (E (J 527 D) D)) D) D) (E (J 557 D) D)) D) (E (J 583 D) D)) (E (J 595 D) D)) D) (E (J 625 D) D)) D) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk286 : (State.search 605 798 211 3).Closed :=
  checkCertificate_sound cert_chunk286 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk287 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 353 D) D)) D) D) (E (J 361 D) D)) D) D) D) D) D) D) (E (J 379 D) D)) D) (E (J 385 D) D)) (E (J 387 D) D)) D) (E (J 393 D) D)) D) D) D) D) D) D) (E (J 419 D) D)) D) D) D) D) (E (J 441 D) D)) (E (J 447 D) D)) D) (E (J 457 D) D)) D) D) (E (J 475 D) D)) (E (J 481 D) D)) D) D) (E (J 501 D) D)) D) D) (E (J 525 D) D)) D) D) (E (J 551 D) D)) D) D) D) D) (E (J 607 D) D)) (E (J 619 D) D)) D) D) (E (J 663 D) D)) D) (E (J 697 D) D)) (E (J 717 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk287 : (State.search 120395 159600 225 2).Closed :=
  checkCertificate_sound cert_chunk287 _ (by decide +kernel)

end OddValuation17
