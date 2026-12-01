import OddValuation17.Certificate035

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk288 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 349 D) D)) D) D) D) D) (E (J 359 D) D)) D) D) (E (J 367 D) D)) D) D) D) D) D) D) (E (J 385 D) D)) D) (E (J 391 D) D)) (E (J 395 D) D)) D) (E (J 401 D) D)) D) D) D) D) D) D) (E (J 429 D) D)) D) D) D) D) (E (J 451 D) D)) (E (J 457 D) D)) D) (E (J 467 D) D)) D) D) (E (J 487 D) D)) (E (J 493 D) D)) D) D) (E (J 515 D) D)) D) D) (E (J 539 D) D)) D) D) (E (J 567 D) D)) D) D) D) D) (E (J 625 D) D)) (E (J 639 D) D)) D) D) (E (J 687 D) D)) D) (E (J 723 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk288 : (State.search 119185 158004 229 2).Closed :=
  checkCertificate_sound cert_chunk288 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk289 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 355 D) D)) D) (E (J 361 D) D)) (E (J 363 D) D)) D) D) D) D) (E (J 373 D) D)) D) D) (E (J 381 D) D)) D) D) D) D) D) D) (E (J 403 D) D)) D) (E (J 409 D) D)) (E (J 413 D) D)) D) (E (J 419 D) D)) D) D) D) D) D) D) (E (J 449 D) D)) D) D) D) D) (E (J 475 D) D)) (E (J 479 D) D)) D) (E (J 493 D) D)) D) D) (E (J 513 D) D)) (E (J 519 D) D)) D) D) (E (J 543 D) D)) D) D) (E (J 571 D) D)) D) D) (E (J 603 D) D)) D) D) D) D) (E (J 669 D) D)) (E (J 685 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk289 : (State.search 116765 154812 235 2).Closed :=
  checkCertificate_sound cert_chunk289 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk290 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 363 D) D)) D) (E (J 367 D) D)) (E (J 369 D) D)) D) D) D) D) (E (J 381 D) D)) D) D) (E (J 389 D) D)) D) D) D) D) D) D) (E (J 411 D) D)) D) (E (J 417 D) D)) (E (J 421 D) D)) D) (E (J 429 D) D)) D) D) D) D) D) D) (E (J 459 D) D)) D) D) D) D) (E (J 487 D) D)) (E (J 493 D) D)) D) (E (J 505 D) D)) D) D) (E (J 527 D) D)) (E (J 535 D) D)) D) D) (E (J 559 D) D)) D) D) (E (J 589 D) D)) D) D) (E (J 623 D) D)) D) D) D) D) (E (J 695 D) D)) (E (J 711 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk290 : (State.search 115555 153216 239 2).Closed :=
  checkCertificate_sound cert_chunk290 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk291 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 605 798 211 3) chunk286) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 120395 159600 225 2) chunk287) (E (J 759 D) D)) D) D) D) D) D) (E (J 941 D) D)) D) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 119185 158004 229 2) chunk288) (E (J 745 D) D)) D) (E (J 791 D) D)) D) D) D) D) D) (E (J 989 D) D)) D) D) D) D) D) (E (J 1377 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 116765 154812 235 2) chunk289) (E (J 739 D) D)) D) (E (J 783 D) D)) (E (J 807 D) D)) D) (E (J 861 D) D)) D) D) D) D) D) (E (J 1103 D) D)) D) D) D) D) D) (E (J 1609 D) D)) (E (J 1751 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 115555 153216 239 2) chunk290) D) D) (E (J 771 D) D)) D) (E (J 817 D) D)) (E (J 843 D) D)) D) (E (J 903 D) D)) D) D) D) D) D) (E (J 1173 D) D)) D) D) D) D) D) (E (J 1761 D) D)) (E (J 1935 D) D)) D) (E (J 2427 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk291 : (State.search 605 798 191 3).Closed :=
  checkCertificate_sound cert_chunk291 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk292 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 381 D) D)) D) D) (E (J 389 D) D)) D) D) D) (E (J 397 D) D)) D) D) (E (J 405 D) D)) D) (E (J 411 D) D)) (E (J 413 D) D)) D) D) D) D) (E (J 429 D) D)) D) D) (E (J 439 D) D)) D) D) D) D) D) D) (E (J 467 D) D)) D) (E (J 475 D) D)) (E (J 479 D) D)) D) (E (J 489 D) D)) D) D) D) D) D) D) (E (J 529 D) D)) D) D) D) D) (E (J 567 D) D)) (E (J 575 D) D)) D) (E (J 591 D) D)) D) D) (E (J 621 D) D)) (E (J 631 D) D)) D) D) (E (J 667 D) D)) D) D) (E (J 709 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk292 : (State.search 109505 145236 257 2).Closed :=
  checkCertificate_sound cert_chunk292 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk293 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 385 D) D)) D) D) (E (J 391 D) D)) D) D) (E (J 397 D) D)) D) D) D) (E (J 407 D) D)) D) D) (E (J 415 D) D)) D) (E (J 421 D) D)) (E (J 425 D) D)) D) D) D) D) (E (J 441 D) D)) D) D) (E (J 451 D) D)) D) D) D) D) D) D) (E (J 479 D) D)) D) (E (J 489 D) D)) (E (J 495 D) D)) D) (E (J 505 D) D)) D) D) D) D) D) D) (E (J 547 D) D)) D) D) D) D) (E (J 587 D) D)) (E (J 595 D) D)) D) (E (J 615 D) D)) D) D) (E (J 645 D) D)) (E (J 657 D) D)) D) D) (E (J 695 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk293 : (State.search 108295 143640 263 2).Closed :=
  checkCertificate_sound cert_chunk293 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk294 : Certificate := (P (P (P (P (P (P (S (State.search 605 798 191 3) chunk291) D) D) D) D) (E (J 187 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 109505 145236 257 2) chunk292) D) D) (E (J 759 D) D)) D) D) D) D) (E (J 867 D) D)) (E (J 895 D) D)) D) D) (E (J 989 D) D)) D) (E (J 1069 D) D)) (E (J 1115 D) D)) D) (E (J 1221 D) D)) D) D) D) D) D) (E (J 1773 D) D)) D) D) D) D) D) (E (J 3575 D) D)) (E (J 4367 D) D)) D) (E (J 8043 D) D)) (E (J 14215 D) D)) D)) D)) (E (J 189 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 108295 143640 263 2) chunk293) D) D) (E (J 741 D) D)) D) D) (E (J 797 D) D)) D) D) D) D) (E (J 917 D) D)) (E (J 947 D) D)) D) D) (E (J 1055 D) D)) D) (E (J 1145 D) D)) (E (J 1197 D) D)) D) (E (J 1321 D) D)) D) D) D) D) D) (E (J 1989 D) D)) D) D) D) D) D) (E (J 4579 D) D)) (E (J 5967 D) D)) D) (E (J 15891 D) D)) (E (J 111709 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk294 : (State.search 605 798 179 3).Closed :=
  checkCertificate_sound cert_chunk294 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk295 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 405 D) D)) D) D) (E (J 411 D) D)) D) (E (J 415 D) D)) D) D) (E (J 423 D) D)) D) D) (E (J 431 D) D)) D) D) D) (E (J 443 D) D)) D) D) (E (J 453 D) D)) D) (E (J 459 D) D)) (E (J 463 D) D)) D) D) D) D) (E (J 481 D) D)) D) D) (E (J 495 D) D)) D) D) D) D) D) D) (E (J 529 D) D)) D) (E (J 541 D) D)) (E (J 547 D) D)) D) (E (J 559 D) D)) D) D) D) D) D) D) (E (J 613 D) D)) D) D) D) D) (E (J 661 D) D)) (E (J 673 D) D)) D) (E (J 697 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk295 : (State.search 104665 138852 275 2).Closed :=
  checkCertificate_sound cert_chunk295 _ (by decide +kernel)

end OddValuation17
