import OddValuation17.Certificate055

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk448 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 263 D) D)) D) D) (E (J 269 D) D)) D) D) D) D) (E (J 283 D) D)) (E (J 285 D) D)) D) D) (E (J 295 D) D)) D) (E (J 301 D) D)) (E (J 305 D) D)) D) (E (J 311 D) D)) D) D) D) D) D) (E (J 339 D) D)) D) D) D) D) D) (E (J 375 D) D)) (E (J 381 D) D)) D) (E (J 397 D) D)) (E (J 407 D) D)) D) D) D) D) (E (J 461 D) D)) (E (J 475 D) D)) D) D) (E (J 521 D) D)) D) D) (E (J 585 D) D)) D) (E (J 639 D) D)) D) D) (E (J 753 D) D)) D) D) (E (J 927 D) D)) (E (J 1011 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk448 : (State.search 330125 436800 145 2).Closed :=
  checkCertificate_sound cert_chunk448 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk449 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 265 D) D)) D) D) (E (J 271 D) D)) D) D) (E (J 277 D) D)) D) D) D) D) (E (J 291 D) D)) (E (J 293 D) D)) D) D) (E (J 303 D) D)) D) (E (J 311 D) D)) (E (J 315 D) D)) D) (E (J 323 D) D)) D) D) D) D) D) (E (J 351 D) D)) D) D) D) D) D) (E (J 389 D) D)) (E (J 397 D) D)) D) (E (J 415 D) D)) (E (J 425 D) D)) D) D) D) D) (E (J 483 D) D)) (E (J 499 D) D)) D) D) (E (J 551 D) D)) D) D) (E (J 623 D) D)) D) (E (J 685 D) D)) D) D) (E (J 817 D) D)) D) D) (E (J 1027 D) D)) (E (J 1129 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk449 : (State.search 325375 430560 149 2).Closed :=
  checkCertificate_sound cert_chunk449 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk450 : Certificate := (P (P (P (P (P (P (P (S (State.search 2375 3120 151 3) chunk447) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 249 D) D)) (E (J 251 D) D)) D) D) (E (J 257 D) D)) D) (E (J 263 D) D)) (E (J 265 D) D)) D) (E (J 271 D) D)) D) D) D) D) D) (E (J 291 D) D)) D) D) D) D) D) (E (J 317 D) D)) (E (J 323 D) D)) D) (E (J 333 D) D)) (E (J 341 D) D)) D) D) D) D) (E (J 377 D) D)) (E (J 387 D) D)) D) D) (E (J 417 D) D)) D) D) (E (J 457 D) D)) D) (E (J 489 D) D)) D) D) (E (J 553 D) D)) D) D) (E (J 641 D) D)) D)) D) D) D) D) (E (P (P (S (State.search 330125 436800 145 2) chunk448) D) D) D)) (E (P (P (P (P (P (S (State.search 325375 430560 149 2) chunk449) D) D) D) D) (E (J 2467 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk450 : (State.search 2375 3120 137 3).Closed :=
  checkCertificate_sound cert_chunk450 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk451 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 281 D) D)) (E (J 283 D) D)) D) D) (E (J 289 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 305 D) D)) D) D) D) D) (E (J 321 D) D)) (E (J 325 D) D)) D) D) (E (J 337 D) D)) D) (E (J 347 D) D)) (E (J 351 D) D)) D) (E (J 361 D) D)) D) D) D) D) D) (E (J 397 D) D)) D) D) D) D) D) (E (J 449 D) D)) (E (J 459 D) D)) D) (E (J 481 D) D)) (E (J 495 D) D)) D) D) D) D) (E (J 577 D) D)) (E (J 597 D) D)) D) D) (E (J 675 D) D)) D) D) (E (J 785 D) D)) D) (E (J 887 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk451 : (State.search 311125 411840 161 2).Closed :=
  checkCertificate_sound cert_chunk451 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk452 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 287 D) D)) (E (J 289 D) D)) D) (E (J 293 D) D)) D) D) (E (J 301 D) D)) (E (J 303 D) D)) D) D) (E (J 311 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 329 D) D)) D) D) D) D) (E (J 349 D) D)) (E (J 353 D) D)) D) D) (E (J 367 D) D)) D) (E (J 377 D) D)) (E (J 383 D) D)) D) (E (J 395 D) D)) D) D) D) D) D) (E (J 439 D) D)) D) D) D) D) D) (E (J 501 D) D)) (E (J 515 D) D)) D) (E (J 545 D) D)) (E (J 561 D) D)) D) D) D) D) (E (J 669 D) D)) (E (J 697 D) D)) D) D) (E (J 807 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk452 : (State.search 301625 399360 173 2).Closed :=
  checkCertificate_sound cert_chunk452 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk453 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 379 D) D)) D) D) D) D) (E (J 399 D) D)) (E (J 403 D) D)) D) (E (J 411 D) D)) D) D) (E (J 425 D) D)) (E (J 429 D) D)) D) D) (E (J 445 D) D)) D) D) (E (J 465 D) D)) D) D) (E (J 485 D) D)) D) D) D) D) (E (J 527 D) D)) (E (J 537 D) D)) D) D) (E (J 569 D) D)) D) (E (J 595 D) D)) (E (J 609 D) D)) D) (E (J 639 D) D)) D) D) D) D) D) (E (J 765 D) D)) D) D) D) D) D) (E (J 977 D) D)) (E (J 1027 D) D)) D) (E (J 1151 D) D)) (E (J 1229 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk453 : (State.search 268375 355680 187 2).Closed :=
  checkCertificate_sound cert_chunk453 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk454 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 405 D) D)) D) D) D) D) D) D) (E (J 433 D) D)) D) D) D) D) (E (J 457 D) D)) (E (J 463 D) D)) D) (E (J 473 D) D)) D) D) (E (J 491 D) D)) (E (J 499 D) D)) D) D) (E (J 521 D) D)) D) D) (E (J 545 D) D)) D) D) (E (J 575 D) D)) D) D) D) D) (E (J 635 D) D)) (E (J 649 D) D)) D) D) (E (J 699 D) D)) D) (E (J 737 D) D)) (E (J 757 D) D)) D) (E (J 807 D) D)) D) D) D) D) D) (E (J 1013 D) D)) D) D) D) D) D) (E (J 1425 D) D)) (E (J 1537 D) D)) D) (E (J 1831 D) D)) (E (J 2031 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk454 : (State.search 258875 343200 191 2).Closed :=
  checkCertificate_sound cert_chunk454 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk455 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 427 D) D)) D) (E (J 435 D) D)) D) D) D) D) D) D) (E (J 467 D) D)) D) D) D) D) (E (J 495 D) D)) (E (J 501 D) D)) D) (E (J 515 D) D)) D) D) (E (J 537 D) D)) (E (J 545 D) D)) D) D) (E (J 571 D) D)) D) D) (E (J 601 D) D)) D) D) (E (J 637 D) D)) D) D) D) D) (E (J 713 D) D)) (E (J 731 D) D)) D) D) (E (J 793 D) D)) D) (E (J 843 D) D)) (E (J 871 D) D)) D) (E (J 935 D) D)) D) D) D) D) D) (E (J 1225 D) D)) D) D) D) D) D) (E (J 1881 D) D)) (E (J 2079 D) D)) D) (E (J 2657 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk455 : (State.search 254125 336960 193 2).Closed :=
  checkCertificate_sound cert_chunk455 _ (by decide +kernel)

end OddValuation17
