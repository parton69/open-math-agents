import OddValuation17.Certificate048

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk392 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 337 D) D)) D) (E (J 341 D) D)) (E (J 345 D) D)) D) (E (J 349 D) D)) D) D) D) D) D) D) (E (J 369 D) D)) D) D) D) D) (E (J 387 D) D)) (E (J 391 D) D)) D) (E (J 399 D) D)) D) D) (E (J 411 D) D)) (E (J 417 D) D)) D) D) (E (J 431 D) D)) D) D) (E (J 449 D) D)) D) D) (E (J 469 D) D)) D) D) D) D) (E (J 507 D) D)) (E (J 517 D) D)) D) D) (E (J 547 D) D)) D) (E (J 571 D) D)) (E (J 583 D) D)) D) (E (J 611 D) D)) D) D) D) D) D) (E (J 723 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk392 : (State.search 45475 60264 207 2).Closed :=
  checkCertificate_sound cert_chunk392 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk393 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) (E (J 359 D) D)) D) D) (E (J 365 D) D)) D) D) D) D) D) D) (E (J 383 (P D D)) D)) D) (E (J 391 D) D)) (E (J 393 D) D)) D) (E (J 399 D) D)) D) D) D) D) D) D) (E (J 427 D) D)) D) D) D) D) (E (J 449 D) D)) (E (J 455 D) D)) D) (E (J 465 D) D)) D) D) (E (J 483 D) D)) (E (J 489 D) D)) D) D) (E (J 511 D) D)) D) D) (E (J 535 D) D)) D) D) (E (J 563 D) D)) D) D) D) D) (E (J 621 D) D)) (E (J 635 D) D)) D) D) (E (J 681 D) D)) D) (E (J 717 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk393 : (State.search 43775 58032 229 2).Closed :=
  checkCertificate_sound cert_chunk393 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk394 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 365 D) D)) D) (E (J 371 D) D)) (E (J 373 D) D)) D) D) D) D) (E (J 385 D) D)) D) D) (E (J 393 D) D)) D) D) D) D) D) D) (E (J 415 D) D)) D) (E (J 421 D) D)) (E (J 425 D) D)) D) (E (J 433 D) D)) D) D) D) D) D) D) (E (J 465 D) D)) D) D) D) D) (E (J 491 D) D)) (E (J 497 D) D)) D) (E (J 511 D) D)) D) D) (E (J 533 D) D)) (E (J 541 D) D)) D) D) (E (J 567 D) D)) D) D) (E (J 595 D) D)) D) D) (E (J 631 D) D)) D) D) D) D) (E (J 705 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk394 : (State.search 42925 56916 241 2).Closed :=
  checkCertificate_sound cert_chunk394 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk395 : Certificate := (P (P (P (P (S (State.search 425 558 109 3) chunk391) (E (J 163 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 45475 60264 207 2) chunk392) D) D) D) (E (J 911 D) D)) (E (J 955 D) D)) D) (E (J 1061 D) D)) (E (J 1125 D) D)) D) D) D) D) (E (J 1665 D) D)) (E (J 1855 D) D)) D) D) (E (J 2889 D) D)) D) D) (E (J 7157 D) D)) D)) (E (J 165 D) D))) D) (E (J 173 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 43775 58032 229 2) chunk393) (E (J 737 D) D)) D) (E (J 783 D) D)) D) D) D) D) D) (E (J 977 D) D)) D) D) D) D) D) (E (J 1355 D) D)) (E (J 1455 D) D)) D) (E (J 1717 D) D)) (E (J 1891 D) D)) D) D) D) D) (E (J 4153 D) D)) (E (J 5575 D) D)) D) D)) (E (J 175 D) D))) (E (J 179 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 42925 56916 241 2) chunk394) (E (J 721 D) D)) D) D) (E (J 783 D) D)) D) (E (J 831 D) D)) (E (J 859 D) D)) D) (E (J 921 D) D)) D) D) D) D) D) (E (J 1201 D) D)) D) D) D) D) D) (E (J 1827 D) D)) (E (J 2013 D) D)) D) (E (J 2551 D) D)) (E (J 2957 D) D)) D) D) D) D) (E (J 19867 D) D))) (E (J 181 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk395 : (State.search 425 558 101 3).Closed :=
  checkCertificate_sound cert_chunk395 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk396 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 391 D) D)) D) (E (J 397 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 411 D) D)) D) D) D) (E (J 421 D) D)) D) D) (E (J 429 D) D)) D) (E (J 435 D) D)) (E (J 439 D) D)) D) D) D) D) (E (J 455 D) D)) D) D) (E (J 467 D) D)) D) D) D) D) D) D) (E (J 497 D) D)) D) (E (J 509 D) D)) (E (J 513 D) D)) D) (E (J 525 D) D)) D) D) D) D) D) D) (E (J 571 D) D)) D) D) D) D) (E (J 613 D) D)) (E (J 623 D) D)) D) (E (J 643 D) D)) D) D) (E (J 679 D) D)) (E (J 691 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk396 : (State.search 41225 54684 269 2).Closed :=
  checkCertificate_sound cert_chunk396 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk397 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 475 D) D)) D) (E (J 479 D) D)) (E (J 483 D) D)) D) (E (J 487 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 503 D) D)) D) (E (J 509 D) D)) D) D) (E (J 517 D) D)) (E (J 519 D) D)) D) D) D) D) (E (J 535 D) D)) (E (J 539 D) D)) D) D) D) D) (E (J 555 D) D)) D) D) D) (E (J 571 D) D)) D) (E (J 579 D) D)) D) D) D) (E (J 597 D) D)) D) D) (E (J 613 D) D)) D) (E (J 623 D) D)) D) D) (E (J 639 D) D)) D) D) (E (J 659 D) D)) D) D) D) (E (J 685 D) D)) D) D) (E (J 709 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk397 : (State.search 37825 50220 353 2).Closed :=
  checkCertificate_sound cert_chunk397 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk398 : Certificate := (E (J 235 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 37825 50220 353 2) chunk397) D) (E (J 725 D) D)) (E (J 735 D) D)) D) D) D) D) (E (J 783 D) D)) D) D) (E (J 817 D) D)) D) D) D) D) D) D) (E (J 917 D) D)) D) (E (J 953 D) D)) (E (J 971 D) D)) D) (E (J 1013 D) D)) D) D) D) D) D) D) (E (J 1201 D) D)) D) D) D) D) (E (J 1405 D) D)) (E (J 1455 D) D)) D) (E (J 1573 D) D)) D) D) (E (J 1799 D) D)) (E (J 1891 D) D)) D) D) (E (J 2253 D) D)) D) D) (E (J 2813 D) D)) D) D) (E (J 3805 D) D)) D) D) D) D) (E (J 10183 D) D)) (E (J 15719 D) D)) D)) (E (J 241 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk398 : (State.power 425 558 89 1 2).Closed :=
  checkCertificate_sound cert_chunk398 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk399 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 587 D) D)) D) D) (E (J 593 D) D)) (E (J 595 D) D)) D) D) (E (J 601 D) D)) D) D) (E (J 609 D) D)) D) D) D) D) (E (J 621 D) D)) D) D) (E (J 629 D) D)) D) D) D) D) D) D) D) D) (E (J 655 D) D)) (E (J 659 D) D)) D) D) D) D) D) (E (J 679 D) D)) D) D) (E (J 689 D) D)) D) (E (J 697 D) D)) D) D) D) (E (J 713 D) D)) D) (E (J 721 D) D)) D) D) D) (E (J 739 D) D)) D) D) D) D) D) (E (J 771 D) D)) D) (E (J 781 D) D)) (E (J 787 D) D)) D) (E (J 799 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk399 : (State.search 35275 46872 457 2).Closed :=
  checkCertificate_sound cert_chunk399 _ (by decide +kernel)

end OddValuation17
