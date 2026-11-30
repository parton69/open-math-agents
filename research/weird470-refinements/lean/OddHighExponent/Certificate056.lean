import OddHighExponent.Certificate055

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk448 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 229 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 257 D) D)) (E (J 263 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 247 D) D)) D) D) (E (J 265 D) D)) (E (J 271 D) D)) D) D) D) D) (E (J 311 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 271 D) D)) D) D) (E (J 291 D) D)) (E (J 297 D) D)) D) D) D) D) (E (J 347 D) D)) (E (J 361 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 289 D) D)) D) D) (E (J 311 D) D)) (E (J 321 D) D)) D) D) D) D) (E (J 379 D) D)) (E (J 395 D) D)) D) D) (E (J 455 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 349 D) D)) D) (E (J 367 D) D)) D) D) (E (J 401 D) D)) D) D) (E (J 447 D) D)) (E (J 465 D) D)) D) D) D) D) (E (J 599 D) D)) (E (J 639 D) D)) D) D) (E (J 811 D) D)) D) (E (J 1007 D) D)) D) D) D) D) D) D) D)) D) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 393 D) D)) D) (E (J 417 D) D)) D) D) (E (J 461 D) D)) D) D) (E (J 523 D) D)) (E (J 547 D) D)) D) D) D) D) (E (J 743 D) D)) (E (J 805 D) D)) D) D) (E (J 1099 D) D)) D) (E (J 1489 D) D)) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk448 : (State.search 4745 6216 109 3).Closed :=
  checkCertificate_sound cert_chunk448 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk449 : Certificate := (P (P (P (P (P (P (S (State.search 4745 6216 109 3) chunk448) (E (J 119 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 421 D) D)) D) (E (J 449 D) D)) D) D) (E (J 501 D) D)) D) D) (E (J 573 D) D)) (E (J 603 D) D)) D) D) D) D) (E (J 849 D) D)) (E (J 933 D) D)) D) D) (E (J 1351 D) D)) D) (E (J 1995 D) D)) D) D) D)) D)) D) (E (J 123 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 495 D) D)) D) (E (J 535 D) D)) D) D) (E (J 611 D) D)) D) D) (E (J 721 D) D)) (E (J 771 D) D)) D) D) D) D) (E (J 1225 D) D)) (E (J 1403 D) D)) D) D) (E (J 2629 D) D)) D) (E (J 7051 D) D)) D)) D)) (E (J 127 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 491 D) D)) D) D) (E (J 547 D) D)) D) (E (J 595 D) D)) D) D) (E (J 691 D) D)) D) D) (E (J 837 D) D)) (E (J 903 D) D)) D) D) D) D) (E (J 1597 D) D)) (E (J 1915 D) D)) D) D) (E (J 5263 D) D)) D)) D)) D) (E (J 133 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 615 D) D)) D) D) (E (J 703 D) D)) D) (E (J 785 D) D)) D) D) (E (J 959 D) D)) D) D) (E (J 1265 D) D)) (E (J 1425 D) D)) D) D) D) D) (E (J 4505 D) D)) (E (J 8501 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk449 : (State.search 4745 6216 97 3).Closed :=
  checkCertificate_sound cert_chunk449 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk450 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 65 84 97 4) chunk441) D) D) D) (E (P (S (State.search 5785 7560 93 3) chunk443) D) D)) D) D) (E (P (P (P (S (State.search 5395 7056 91 3) chunk445) (E (J 121 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 427 D) D)) D) D) (E (J 469 D) D)) D) (E (J 503 D) D)) D) D) (E (J 569 D) D)) D) D) (E (J 665 D) D)) (E (J 707 D) D)) D) D) D) D) (E (J 1069 D) D)) (E (J 1203 D) D)) D) D) (E (J 2005 D) D)) D) (E (J 3847 D) D)) D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (S (State.search 5135 6720 97 3) chunk447) D) D) D) (E (J 131 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 575 D) D)) D) D) (E (J 653 D) D)) D) (E (J 721 D) D)) D) D) (E (J 869 D) D)) D) D) (E (J 1111 D) D)) (E (J 1231 D) D)) D) D) D) D) (E (J 3011 D) D)) (E (J 4391 D) D)) D) D)) D)) D) D) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 887 D) D)) D) D) (E (J 1071 D) D)) D) D) (E (J 1375 D) D)) D) (E (J 1719 D) D)) D) D) (E (J 2871 D) D)) D) D) (E (J 10321 D) D)) (E (J 116487 D) D))) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (S (State.search 4745 6216 97 3) chunk449) D) D) D) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1037 D) D)) (E (J 1107 D) D)) D) D) (E (J 1409 D) D)) D) D) (E (J 1985 D) D)) D) (E (J 2797 D) D)) D) D) (E (J 8041 D) D)) D)) D)) D) D) (E (J 175 (P (P (P (P (P D D) D) (E (J 6209 D) D)) (E (J 10033 D) D)) D)) D)) D) (E (J 195 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk450 : (State.search 65 84 73 4).Closed :=
  checkCertificate_sound cert_chunk450 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk451 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 251 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 267 D) D)) D) D) (E (J 285 D) D)) (E (J 293 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 273 D) D)) D) D) (E (J 295 D) D)) (E (J 303 D) D)) D) D) D) D) (E (J 353 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 301 D) D)) D) D) (E (J 327 D) D)) (E (J 335 D) D)) D) D) D) D) (E (J 401 D) D)) (E (J 419 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 325 D) D)) D) D) (E (J 353 D) D)) (E (J 365 D) D)) D) D) D) D) (E (J 443 D) D)) (E (J 465 D) D)) D) D) (E (J 549 D) D)) D) D)) D) D) D) D) D) D) (E (J 117 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 401 D) D)) D) (E (J 427 D) D)) D) D) (E (J 475 D) D)) D) D) (E (J 539 D) D)) (E (J 565 D) D)) D) D) D) D) (E (J 777 D) D)) (E (J 845 D) D)) D) D) (E (J 1175 D) D)) D) (E (J 1633 D) D)) D) D) D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk451 : (State.search 4615 6048 111 3).Closed :=
  checkCertificate_sound cert_chunk451 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk452 : Certificate := (P (P (P (P (P (S (State.search 4615 6048 111 3) chunk451) (E (J 121 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 461 D) D)) D) (E (J 495 D) D)) D) D) (E (J 559 D) D)) D) D) (E (J 651 D) D)) (E (J 691 D) D)) D) D) D) D) (E (J 1035 D) D)) (E (J 1161 D) D)) D) D) (E (J 1889 D) D)) D) (E (J 3441 D) D)) D) D)) D)) (E (J 125 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 501 D) D)) D) (E (J 541 D) D)) D) D) (E (J 619 D) D)) D) D) (E (J 733 D) D)) (E (J 783 D) D)) D) D) D) D) (E (J 1257 D) D)) (E (J 1447 D) D)) D) D) (E (J 2783 D) D)) D) (E (J 8283 D) D))) D)) D) (E (J 131 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 543 D) D)) D) D) (E (J 611 D) D)) D) (E (J 671 D) D)) D) D) (E (J 797 D) D)) D) D) (E (J 995 D) D)) (E (J 1091 D) D)) D) D) D) D) (E (J 2293 D) D)) (E (J 3015 D) D)) D) D)) D)) (E (J 133 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 605 D) D)) D) D) (E (J 693 D) D)) D) (E (J 771 D) D)) D) D) (E (J 939 D) D)) D) D) (E (J 1229 D) D)) (E (J 1379 D) D)) D) D) D) D) (E (J 4073 D) D)) (E (J 7079 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk452 : (State.search 4615 6048 101 3).Closed :=
  checkCertificate_sound cert_chunk452 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk453 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 293 D) D)) D) D) (E (J 317 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 341 D) D)) D) D) (E (J 375 D) D)) (E (J 387 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 355 D) D)) D) D) (E (J 389 D) D)) (E (J 403 D) D)) D) D) D) D) (E (J 501 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 367 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 447 D) D)) (E (J 465 D) D)) D) D) D) D) (E (J 601 D) D)) (E (J 641 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 403 D) D)) D) D) (E (J 445 D) D)) D) D) (E (J 501 D) D)) (E (J 525 D) D)) D) D) D) D) (E (J 701 D) D)) (E (J 757 D) D)) D) D) (E (J 1009 D) D)) D) D)) D) D) D) D) D) D) (E (J 129 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 603 D) D)) D) (E (J 661 D) D)) D) D) (E (J 783 D) D)) D) D) (E (J 975 D) D)) (E (J 1065 D) D)) D) D) D) D) (E (J 2181 D) D)) (E (J 2823 D) D)) D) D) (E (J 44981 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk453 : (State.search 4355 5712 113 3).Closed :=
  checkCertificate_sound cert_chunk453 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk454 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 4355 5712 113 3) chunk453) D) (E (J 135 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 649 D) D)) D) D) (E (J 749 D) D)) D) (E (J 841 D) D)) D) D) (E (J 1045 D) D)) D) D) (E (J 1419 D) D)) (E (J 1623 D) D)) D) D) D) D) (E (J 7327 D) D)) (E (J 31039 D) D))) D)) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 729 D) D)) D) D) (E (J 857 D) D)) D) (E (J 981 D) D)) D) D) (E (J 1273 D) D)) D) D) (E (J 1871 D) D)) (E (J 2241 D) D)) D) D) D) D)) D)) D) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 987 D) D)) D) D) (E (J 1241 D) D)) D) (E (J 1517 D) D)) D) D) (E (J 2345 D) D)) D) D) (E (J 5719 D) D)) (E (J 11553 D) D))) D)) (E (J 151 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 985 D) D)) D) D) (E (J 1217 D) D)) D) D) (E (J 1625 D) D)) D) (E (J 2131 D) D)) D) D) (E (J 4237 D) D)) D) D)) D)) D) (E (J 161 (P (P (P (P (P (P (P (P (P (P D (E (J 1489 D) D)) (E (J 1639 D) D)) D) D) (E (J 2397 D) D)) D) D) (E (J 4743 D) D)) D) (E (J 15447 D) D))) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) D)) D) (E (J 257 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk454 : (State.search 4355 5712 79 3).Closed :=
  checkCertificate_sound cert_chunk454 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk455 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 489 D) D)) D) D) D)) (E (P (P (P (P (P (P D D) D) (E (J 511 D) D)) D) D) (E (J 587 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 585 D) D)) D) D) (E (J 677 D) D)) D) D) (E (J 817 D) D)) (E (J 881 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 623 D) D)) D) D) (E (J 729 D) D)) D) D) (E (J 893 D) D)) (E (J 971 D) D)) D) D) D) D) (E (J 1815 D) D)) D)) D) D) (E (J 133 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 705 D) D)) D) (E (J 787 D) D)) D) D) (E (J 963 D) D)) D) D) (E (J 1271 D) D)) (E (J 1431 D) D)) D) D) D) D) (E (J 4567 D) D)) (E (J 8721 D) D)) D)) D)) D) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 847 D) D)) D) (E (J 967 D) D)) D) D) (E (J 1251 D) D)) D) D) (E (J 1823 D) D)) (E (J 2175 D) D)) D) D) D) D)) D)) D) D) D) D) D) D) (E (J 161 (P (P (P (P (P (P (P (P D D) D) (E (J 2393 D) D)) D) D) (E (J 4733 D) D)) D) (E (J 15345 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk455 : (State.search 3965 5208 113 3).Closed :=
  checkCertificate_sound cert_chunk455 _ (by decide +kernel)

end OddHighExponent
