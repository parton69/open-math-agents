import OddValuation17.Certificate093

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk752 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 1309 1728 251 3) chunk751) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 431 D) D)) (E (J 437 D) D)) D) (E (J 447 D) D)) D) D) (E (J 463 D) D)) (E (J 469 D) D)) D) D) (E (J 489 D) D)) D) D) (E (J 511 D) D)) D) D) (E (J 535 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 439 D) D)) (E (J 443 D) D)) D) (E (J 453 D) D)) D) D) (E (J 471 D) D)) (E (J 477 D) D)) D) D) (E (J 497 D) D)) D) D) (E (J 519 D) D)) D) D) (E (J 547 D) D)) D) D) D) D) (E (J 601 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 461 D) D)) (E (J 465 D) D)) D) (E (J 477 D) D)) D) D) (E (J 495 D) D)) (E (J 503 D) D)) D) D) (E (J 525 D) D)) D) D) (E (J 551 D) D)) D) D) (E (J 581 D) D)) D) D) D) D) (E (J 641 D) D)) (E (J 657 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk752 : (State.search 1309 1728 233 3).Closed :=
  checkCertificate_sound cert_chunk752 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk753 : Certificate := (P (P (P (S (State.search 1309 1728 233 3) chunk752) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 451 D) D)) D) D) D) D) (E (J 477 D) D)) (E (J 483 D) D)) D) (E (J 495 D) D)) D) D) (E (J 515 D) D)) (E (J 523 D) D)) D) D) (E (J 547 D) D)) D) D) (E (J 575 D) D)) D) D) (E (J 607 D) D)) D) D) D) D) (E (J 673 D) D)) (E (J 691 D) D)) D) D) (E (J 745 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 459 D) D)) D) D) D) D) (E (J 485 D) D)) (E (J 491 D) D)) D) (E (J 505 D) D)) D) D) (E (J 525 D) D)) (E (J 533 D) D)) D) D) (E (J 559 D) D)) D) D) (E (J 587 D) D)) D) D) (E (J 621 D) D)) D) D) D) D) (E (J 691 D) D)) (E (J 709 D) D)) D) D) (E (J 767 D) D)) D) (E (J 813 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk753 : (State.search 1309 1728 227 3).Closed :=
  checkCertificate_sound cert_chunk753 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk754 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 1309 1728 227 3) chunk753) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 475 D) D)) D) D) D) D) (E (J 505 D) D)) (E (J 511 D) D)) D) (E (J 525 D) D)) D) D) (E (J 547 D) D)) (E (J 557 D) D)) D) D) (E (J 583 D) D)) D) D) (E (J 615 D) D)) D) D) (E (J 653 D) D)) D) D) D) D) (E (J 731 D) D)) (E (J 751 D) D)) D) D) (E (J 817 D) D)) D) (E (J 869 D) D)) (E (J 899 D) D)) D) D)) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 541 D) D)) D) D) D) D) (E (J 579 D) D)) (E (J 587 D) D)) D) (E (J 605 D) D)) D) D) (E (J 637 D) D)) (E (J 647 D) D)) D) D) (E (J 685 D) D)) D) D) (E (J 729 D) D)) D) D) (E (J 783 D) D)) D) D) D) D) (E (J 899 D) D)) (E (J 927 D) D)) D) D) (E (J 1031 D) D)) D) (E (J 1117 D) D)) (E (J 1167 D) D)) D) (E (J 1285 D) D)) D) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk754 : (State.search 1309 1728 211 3).Closed :=
  checkCertificate_sound cert_chunk754 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk755 : Certificate := (P (P (P (P (P (P (P (S (State.search 1309 1728 211 3) chunk754) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 583 D) D)) D) D) D) D) D) D) (E (J 641 D) D)) D) D) D) D) (E (J 693 D) D)) (E (J 705 D) D)) D) (E (J 733 D) D)) D) D) (E (J 777 D) D)) (E (J 795 D) D)) D) D) (E (J 851 D) D)) D) D) (E (J 921 D) D)) D) D) (E (J 1007 D) D)) D) D) D) D) (E (J 1207 D) D)) (E (J 1261 D) D)) D) D) (E (J 1457 D) D)) D) (E (J 1637 D) D)) (E (J 1745 D) D)) D) (E (J 2023 D) D)) D) D) D) D) D) (E (J 4163 D) D)) D) D) D) D) D) D)) (E (J 201 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 599 D) D)) D) D) D) D) D) D) (E (J 661 D) D)) D) D) D) D) (E (J 719 D) D)) (E (J 731 D) D)) D) (E (J 761 D) D)) D) D) (E (J 809 D) D)) (E (J 827 D) D)) D) D) (E (J 891 D) D)) D) D) (E (J 967 D) D)) D) D) (E (J 1061 D) D)) D) D) D) D) (E (J 1287 D) D)) (E (J 1347 D) D)) D) D) (E (J 1575 D) D)) D) (E (J 1785 D) D)) (E (J 1915 D) D)) D) (E (J 2255 D) D)) D) D) D) D) D) (E (J 5277 D) D)) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk755 : (State.search 1309 1728 197 3).Closed :=
  checkCertificate_sound cert_chunk755 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk756 : Certificate := (P (P (P (S (State.search 1309 1728 197 3) chunk755) D) (E (J 207 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 623 D) D)) D) (E (J 641 D) D)) D) D) D) D) D) D) (E (J 711 D) D)) D) D) D) D) (E (J 777 D) D)) (E (J 793 D) D)) D) (E (J 827 D) D)) D) D) (E (J 885 D) D)) (E (J 907 D) D)) D) D) (E (J 981 D) D)) D) D) (E (J 1075 D) D)) D) D) (E (J 1195 D) D)) D) D) D) D) (E (J 1487 D) D)) (E (J 1567 D) D)) D) D) (E (J 1885 D) D)) D) (E (J 2195 D) D)) (E (J 2395 D) D)) D) (E (J 2953 D) D)) D) D) D) D) D) (E (J 11793 D) D)) D)) D)) (E (J 209 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 645 D) D)) D) (E (J 663 D) D)) D) D) D) D) D) D) (E (J 739 D) D)) D) D) D) D) (E (J 811 D) D)) (E (J 829 D) D)) D) (E (J 865 D) D)) D) D) (E (J 929 D) D)) (E (J 953 D) D)) D) D) (E (J 1037 D) D)) D) D) (E (J 1141 D) D)) D) D) (E (J 1277 D) D)) D) D) D) D) (E (J 1617 D) D)) (E (J 1713 D) D)) D) D) (E (J 2099 D) D)) D) (E (J 2489 D) D)) (E (J 2751 D) D)) D) (E (J 3513 D) D)) D) D) D) D) D) (E (J 32455 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk756 : (State.search 1309 1728 191 3).Closed :=
  checkCertificate_sound cert_chunk756 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk757 : Certificate := (P (P (P (P (P (P (S (State.search 1309 1728 191 3) chunk756) D) D) D) D) (E (J 223 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 757 D) D)) D) (E (J 779 D) D)) (E (J 793 D) D)) D) (E (J 819 D) D)) D) D) D) D) D) D) (E (J 939 D) D)) D) D) D) D) (E (J 1059 D) D)) (E (J 1087 D) D)) D) (E (J 1153 D) D)) D) D) (E (J 1269 D) D)) (E (J 1315 D) D)) D) D) (E (J 1479 D) D)) D) D) (E (J 1701 D) D)) D) D) (E (J 2019 D) D)) D) D) D) D) (E (J 3025 D) D)) (E (J 3379 D) D)) D) D) (E (J 5303 D) D)) D) (E (J 8777 D) D)) (E (J 13221 D) D)) D)) D)) (E (J 225 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 793 D) D)) D) (E (J 819 D) D)) (E (J 833 D) D)) D) (E (J 863 D) D)) D) D) D) D) D) D) (E (J 997 D) D)) D) D) D) D) (E (J 1133 D) D)) (E (J 1165 D) D)) D) (E (J 1239 D) D)) D) D) (E (J 1375 D) D)) (E (J 1429 D) D)) D) D) (E (J 1627 D) D)) D) D) (E (J 1899 D) D)) D) D) (E (J 2305 D) D)) D) D) D) D) (E (J 3717 D) D)) (E (J 4265 D) D)) D) D) (E (J 7861 D) D)) D) (E (J 19031 D) D)) (E (J 70223 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk757 : (State.search 1309 1728 179 3).Closed :=
  checkCertificate_sound cert_chunk757 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk758 : Certificate := (P (P (P (P (P (P (S (State.search 1309 1728 179 3) chunk757) D) D) (E (J 235 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 937 D) D)) D) (E (J 973 D) D)) (E (J 993 D) D)) D) (E (J 1035 D) D)) D) D) D) D) D) D) (E (J 1235 D) D)) D) D) D) D) (E (J 1449 D) D)) (E (J 1503 D) D)) D) (E (J 1629 D) D)) D) D) (E (J 1873 D) D)) (E (J 1973 D) D)) D) D) (E (J 2369 D) D)) D) D) (E (J 2997 D) D)) D) D) (E (J 4149 D) D)) D) D) D) D) (E (J 13089 D) D)) (E (J 23911 D) D)) D)) D)) D) D) (E (J 247 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 1161 D) D)) D) (E (J 1217 D) D)) (E (J 1249 D) D)) D) (E (J 1317 D) D)) D) D) D) D) D) D) (E (J 1657 D) D)) D) D) D) D) (E (J 2069 D) D)) (E (J 2181 D) D)) D) (E (J 2455 D) D)) D) D) (E (J 3053 D) D)) (E (J 3331 D) D)) D) D) (E (J 4637 D) D)) D) D) (E (J 7859 D) D)) D) D) (E (J 28917 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk758 : (State.search 1309 1728 167 3).Closed :=
  checkCertificate_sound cert_chunk758 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk759 : Certificate := (P (P (P (P (P (S (State.search 1309 1728 167 3) chunk758) D) (E (J 257 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 1397 D) D)) D) (E (J 1481 D) D)) (E (J 1527 D) D)) D) (E (J 1631 D) D)) D) D) D) D) D) D) (E (J 2185 D) D)) D) D) D) D) (E (J 2963 D) D)) (E (J 3201 D) D)) D) (E (J 3831 D) D)) D) D) (E (J 5511 D) D)) (E (J 6489 D) D)) D) D) (E (J 14367 D) D)) D) D)) D)) D) D) (E (J 273 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1625 D) D)) D) D) D) D) D) D) (E (J 2073 D) D)) D) (E (J 2263 D) D)) (E (J 2373 D) D)) D) (E (J 2633 D) D)) D) D) D) D) D) D) (E (J 4453 D) D)) D) D) D) D) (E (J 9585 D) D)) (E (J 12615 D) D)) D) (E (J 35635 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk759 : (State.search 1309 1728 157 3).Closed :=
  checkCertificate_sound cert_chunk759 _ (by decide +kernel)

end OddValuation17
